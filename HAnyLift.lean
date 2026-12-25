module

public import HAnyZero

@[expose] public section

namespace Formal384b.HubPath
open H11Rank (degreeOn)
open H11SinglePendant (actualHigh actualHighCard memHigh)
variable {n : Nat} {G : Graph n} {H : Finset (Fin n)} {s : Fin n}

def Success (G : Graph n) (h : Nat) : Prop :=
  (∃ O : VertexSet n, Omittable G O ∧ cardinal O = (h+2)/2) ∧
  (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - (h+2)/2) ∧
  gammaTwo G ≤ n - (triangleValueCount G+1)/2

theorem markCard (B : Finset (Fin n)) :
    cardinal (fun i => decide (i ∈ B)) = B.card := by
  let L := (List.finRange n).filter fun i => decide (i ∈ B)
  change L.length = B.card
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have eq : L.toFinset = B := by ext x; simp [L]
  rw [← List.toFinset_card_of_nodup nd,eq]

theorem successOfOmission (G : Graph n) (h : Nat) (q : triangleValueCount G ≤ h+1)
    (O : VertexSet n) (ok : Omittable G O) (size : cardinal O = (h+2)/2) :
    Success G h := by
  have comp := cardinal_complement O
  have td := (omittable_complement_iff G O).mp ok
  have bound := (gammaTwo_spec G).2 _ td
  exact ⟨⟨O,ok,size⟩,⟨complement O,td,by omega⟩,by omega⟩

/-- A half-sized retained side in H minus s, meeting a real neighbor
    of s, gives exactly ceil((|H|+1)/2) simultaneous omissions in G. -/
theorem Pass.finish (P : Pass G H s) (hs : s ∈ H)
    (z : Fin n) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : triangleValueCount G ≤ H.card+1) : Success G H.card := by
  obtain ⟨D,sub,half,⟨t,td,st⟩,covered⟩ := P
  obtain ⟨B,db,bk,bc⟩ := Finset.exists_subsuperset_card_eq sub
    (show D.card ≤ (H.erase s).card / 2 by omega) (by omega)
  have bh : B ⊆ H := bk.trans (Finset.erase_subset _ _)
  let M := H \ B
  let O : VertexSet n := fun i => decide (i ∈ M)
  have size : cardinal O = (H.card+2)/2 := by
    rw [markCard]
    change (H \ B).card = _
    rw [Finset.card_sdiff_of_subset bh,bc,Finset.card_erase_of_mem hs]
    have pos := Finset.card_pos.mpr ⟨s,hs⟩
    omega
  have kept (i) (id' : i ∈ D) : O i = false := by
    simp [O,M,db id']
  refine successOfOmission G H.card q O ?_ size
  intro x hx
  obtain ⟨xh,xb⟩ := Finset.mem_sdiff.mp (show x ∈ H \ B from of_decide_eq_true hx)
  by_cases xs : x = s
  · subst x
    have th := bh (db td)
    exact ⟨z,t,(fun eq => hz (eq.symm ▸ th)),sz,st,by simp [O,M,hz],kept t td⟩
  have high : 1 < (H12Two.neigh G x D).card :=
    covered x (Finset.mem_erase.mpr ⟨xs,xh⟩) (fun h => xb (db h))
  obtain ⟨v,hv,w,hw,ne⟩ := Finset.one_lt_card.mp high
  obtain ⟨vd,xv⟩ := Finset.mem_filter.mp hv
  obtain ⟨wd,xw⟩ := Finset.mem_filter.mp hw
  exact ⟨v,w,ne,xv,xw,kept _ vd,kept _ wd⟩

/-- Any omitted set in the supported subgraph lifts pointwise. -/
theorem fromRestriction (G : Graph n) (H : Finset (Fin n))
    (q : triangleValueCount G ≤ H.card+1)
    (S : Success (H12Trim.restrict G H) H.card) : Success G H.card := by
  obtain ⟨O,ok,size⟩ := S.1
  exact successOfOmission G H.card q O (H12Trim.liftOmission G H O ok) size

theorem rigid (G : Graph n) (H : Finset (Fin n))
    (q : H.card + 1 ≤ triangleValueCount G)
    (zero : ∀ v, v ∉ H → G.trianglesAt v = 0) : H12Trim.Rigid G H :=
  ⟨fun v _ => H12ZeroStructure.supported G H zero v,
    (H12ZeroStructure.positiveRanks G H q zero).1,(H12ZeroStructure.positiveRanks G H q zero).2⟩

#print axioms Formal384b.HubPath.Pass.finish
#print axioms Formal384b.HubPath.fromRestriction
#print axioms Formal384b.HubPath.rigid
end Formal384b.HubPath
