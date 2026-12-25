module

public import H12Canonical1026Orbit
public import H12ExactKeeperClauses
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace H12Profile1026Emitter
open H12LexMinMatrix (pull)

private theorem pairsNodup (L : List V) (hL : L.Nodup) : (pairs L).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    exact List.Nodup.map (fun a b h => congrArg Prod.snd h)
      (List.filter_sublist.nodup hL)
  · exact hL.imp fun {a b} ne x ha hb => by
      obtain ⟨y,_,h⟩ := List.mem_map.mp ha
      obtain ⟨z,_,k⟩ := List.mem_map.mp hb
      exact ne (congrArg Prod.fst (h.trans k.symm))

private def triset (G : V → V → Bool) (t : V) :=
  ((pairs (nbr G t)).filter (fun p => G p.1 p.2)).toFinset

private theorem triCard (G : V → V → Bool) (t : V) :
    (triset G t).card = H12TrueFin11TriangleRank.nativeRank G t := by
  have nd : (nbr G t).Nodup := List.filter_sublist.nodup (List.nodup_finRange 11)
  exact (List.toFinset_card_of_nodup
    (List.filter_sublist.nodup (pairsNodup _ nd))).trans
      (H12TrueFin11TriangleRank.canonicalRankIsNative G t)

private theorem triMem (G : V → V → Bool) (t a b : V) :
    (a,b) ∈ triset G t ↔ a < b ∧ G t a = true ∧ G t b = true ∧ G a b = true := by
  simp only [triset,List.mem_toFinset,List.mem_filter,pairs,List.mem_flatMap,List.mem_map,
    nbr,vs,List.mem_finRange,true_and,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,tx,y,⟨ty,xy⟩,rfl,rfl⟩,edge⟩
    exact ⟨xy,tx,ty,edge⟩
  · rintro ⟨xy,tx,ty,edge⟩
    exact ⟨⟨a,tx,b,⟨ty,xy⟩,rfl,rfl⟩,edge⟩

private def carry (σ : Equiv.Perm V) (p : V × V) : V × V :=
  if σ p.1 < σ p.2 then (σ p.1,σ p.2) else (σ p.2,σ p.1)

private theorem carryMem (G : V → V → Bool) (sym : ∀ i j, G i j = G j i)
    (t : V) (σ : Equiv.Perm V) (p : V × V) (h : p ∈ triset (pull G σ) t) :
    carry σ p ∈ triset G (σ t) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨lt,ta,tb,e⟩ := (triMem _ _ a b).mp h
  have ne : σ a ≠ σ b := fun eq => (ne_of_lt lt) (σ.injective eq)
  by_cases cmp : σ a < σ b
  · simp only [carry,if_pos cmp]
    exact (triMem _ _ _ _).mpr ⟨cmp,ta,tb,e⟩
  · simp only [carry,if_neg cmp]
    exact (triMem _ _ _ _).mpr ⟨lt_of_le_of_ne (le_of_not_gt cmp) (Ne.symm ne),tb,ta,
      (sym (σ b) (σ a)).trans e⟩

private theorem carryBack (σ : Equiv.Perm V) (p : V × V) (hp : p.1 < p.2) :
    carry σ.symm (carry σ p) = p := by
  obtain ⟨a,b⟩ := p
  change a < b at hp
  by_cases cmp : σ a < σ b <;> simp [carry,cmp,hp,not_lt.mpr (le_of_lt hp)]

theorem nativeRankPull (G : V → V → Bool) (sym : ∀ i j, G i j = G j i)
    (t : V) (σ : Equiv.Perm V) :
    H12TrueFin11TriangleRank.nativeRank (pull G σ) t =
      H12TrueFin11TriangleRank.nativeRank G (σ t) := by
  rw [← triCard,← triCard]
  apply Finset.card_bij' (fun p _ => carry σ p) (fun p _ => carry σ.symm p)
  · exact carryMem G sym t σ
  · intro p hp
    have pullBack : pull (pull G σ) σ.symm = G := by
      funext x y
      simp [pull]
    have k := carryMem (pull G σ) (fun i j => sym _ _) (σ t) σ.symm p
    rw [pullBack,Equiv.symm_apply_apply] at k
    exact k hp
  · rintro ⟨a,b⟩ hp
    exact carryBack σ (a,b) ((triMem _ _ a b).mp hp).1
  · rintro ⟨a,b⟩ hp
    exact carryBack σ.symm (a,b) ((triMem _ _ a b).mp hp).1

private theorem sizePull (d : V → Bool) (σ : Equiv.Perm V) :
    (sideIn (fun i => d (σ.symm i))).length = (sideIn d).length := by
  have nd (e : V → Bool) : (sideIn e).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange 11)
  rw [← List.toFinset_card_of_nodup (nd _),← List.toFinset_card_of_nodup (nd d)]
  apply Finset.card_equiv σ.symm
  intro i
  simp [sideIn,vs]

theorem keeperBack (G : V → V → Bool) (σ : Equiv.Perm V) (fix0 : σ 0 = 0) (fix1 : σ 1 = 1)
    (hk : H12ExactKeeperClauses.FiveKeep (pull G σ)) :
    H12ExactKeeperClauses.FiveKeep G := by
  obtain ⟨d,⟨sz,anchor⟩,guards⟩ := hk
  let e : V → Bool := fun x => d (σ.symm x)
  have eq (x : V) : e (σ x) = d x := by simp [e]
  have a0 : e 0 = d 0 := by simpa only [fix0] using eq 0
  have a1 : e 1 = d 1 := by simpa only [fix1] using eq 1
  refine ⟨e,⟨(sizePull d σ).trans sz,by rwa [a0,a1]⟩,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := σ.surjective x
  rw [eq] at hx
  obtain ⟨a,b,ab,da,db,ia,ib⟩ := guards i hx
  have ta := (eq a).trans da
  have tb := (eq b).trans db
  have ne : σ a ≠ σ b := fun z => (ne_of_lt ab) (σ.injective z)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨σ a,σ b,lt,ta,tb,ia,ib⟩
  · exact ⟨σ b,σ a,gt,tb,ta,ib,ia⟩

#print axioms H12Profile1026Emitter.nativeRankPull
#print axioms H12Profile1026Emitter.keeperBack
end H12Profile1026Emitter
