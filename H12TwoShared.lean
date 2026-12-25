module

public import H12TwoFrame

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn)
variable {n : Nat} {G : Graph n}

def fails (G : Graph n) (s : Fin n) (Q : Finset (Finset (Fin n))) (x : Fin n) :=
  Q.filter (fun B => x ∉ B ∧ (G.adj x s).toNat + degreeOn G B x < 2)

theorem degPos (G : Graph n) (x y : Fin n) (U : Finset (Fin n))
    (hy : y ∈ U) (edge : G.adj x y = true) : 0 < degreeOn G U x :=
  Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,edge⟩⟩

theorem sharedQ (F : Frame G) (p q t : Fin n)
    (pu : p ∈ F.U) (qu : q ∈ F.U) (pq : p ≠ q)
    (qp : q ∈ F.P) (qr : q ∉ F.R)
    (one : (G.adj q F.s).toNat + (G.adj q p).toNat = 1) :
    (fails G F.s (sharedPool F.U p q t) q).card ≤
      4 + (if F.d q = 4 then 12 else 0) := by
  let A := (F.U.erase p).erase q
  have q' : q ∈ F.U.erase p := Finset.mem_erase.mpr ⟨Ne.symm pq,qu⟩
  have seven : A.card = 7 := by
    rw [Finset.card_erase_of_mem q',Finset.card_erase_of_mem pu,F.nine]
  have d : F.d q = 2 + degreeOn G A q := by
    have e := degInsert G q p (F.U.erase p) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase pu] at e
    simp only [Frame.d,weight,A,degErase,if_pos qp,if_neg qr]
    omega
  have lo : 4 ≤ F.d q := F.floor q qu
  have hi := degBound G q A
  have bound : degreeOn G A q < 8 := by omega
  rw [d]
  refine le_trans ?_ (sharedPort ⟨degreeOn G A q,bound⟩ (by change 2 ≤ degreeOn G A q; omega))
  have size : ((avoid G q A).powersetCard 3).card = (7-degreeOn G A q).choose 3 := by
    rw [Finset.card_powersetCard,sizeAvoid,seven]
  refine le_trans ?_ (le_of_eq size)
  have keepP {B} (h : B ∈ fails G F.s (sharedPool F.U p q t) q) : p ∈ B := by
    obtain ⟨pool,off,_⟩ := Finset.mem_filter.mp h
    exact ((sharedMem _ _ _ _ _).mp pool).2.2.resolve_right (fun a => off a.1)
  apply Finset.card_le_card_of_injOn (fun B => B.erase p)
  · intro B hb
    have bp := keepP hb
    obtain ⟨pool,off,low⟩ := Finset.mem_filter.mp hb
    obtain ⟨sub,sz,_⟩ := (sharedMem _ _ _ _ _).mp pool
    have included : B.erase p ⊆ A := by
      rw [Finset.subset_erase]
      exact ⟨Finset.erase_subset_erase p sub,fun h => off (Finset.mem_erase.mp h).2⟩
    have e := degInsert G q p (B.erase p) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase bp] at e
    change B.erase p ∈ _
    exact Finset.mem_powersetCard.mpr ⟨avoidIfZero G q A _ included (by omega),
      by rw [Finset.card_erase_of_mem bp,sz]⟩
  · intro B hb C hc same
    change B.erase p = C.erase p at same
    exact (Finset.insert_erase (keepP hb)).symm.trans
      ((congrArg (insert p) same).trans (Finset.insert_erase (keepP hc)))

theorem shared (F : Frame G) (p q t : Fin n) (pq : p ≠ q) (pt : p ≠ t) (qt : q ≠ t)
    (P : F.P = {p,q}) (R : F.R = {p,t}) : ∃ B, Good F B := by
  have pp : p ∈ F.P := by simp [P]
  have qp : q ∈ F.P := by simp [P]
  have pr : p ∈ F.R := by simp [R]
  have tr : t ∈ F.R := by simp [R]
  have qr : q ∉ F.R := by simp [R,Ne.symm pq,qt]
  have pu := F.ps pp
  have qu := F.ps qp
  have tu := F.rs tr
  obtain ⟨sp,ep⟩ := F.rGuard p pr t tr pt
  obtain ⟨st,et⟩ := F.rGuard t tr p pr (Ne.symm pt)
  let W := ((F.U.erase p).erase q).erase t
  let Q := sharedPool F.U p q t
  let bad := fails G F.s Q
  have pool : Q.card = 71 := sharedCount F.U F.nine p q t pu qu tu pq pt qt
  have six : W.card = 6 := by
    have m : q ∈ F.U.erase p := Finset.mem_erase.mpr ⟨Ne.symm pq,qu⟩
    have l : t ∈ (F.U.erase p).erase q := Finset.mem_erase.mpr
      ⟨Ne.symm qt,Finset.mem_erase.mpr ⟨Ne.symm pt,tu⟩⟩
    rw [Finset.card_erase_of_mem l,Finset.card_erase_of_mem m,Finset.card_erase_of_mem pu,F.nine]
  have sub : insert q W ⊆ F.U := by
    intro w h
    rcases Finset.mem_insert.mp h with e|m
    · exact e.symm ▸ qu
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp m).2).2).2
  have qout : q ∉ W := by simp [W]
  have qb : (bad q).card ≤ 4 + (if F.d q = 4 then 12 else 0) :=
    sharedQ F p q t pu qu pq qp qr (F.pOne q qp p pp (Ne.symm pq) sp)
  have wb : ∀ w ∈ W, (bad w).card ≤ 5 + (if F.d w = 4 then 12 else 0) := by
    intro w hw
    obtain ⟨wt,h1⟩ := Finset.mem_erase.mp hw
    obtain ⟨wq,h2⟩ := Finset.mem_erase.mp h1
    obtain ⟨wp,u⟩ := Finset.mem_erase.mp h2
    exact plainRow F w u (by simp [P,wp,wq]) (by simp [R,wp,wt]) Q Finset.sdiff_subset
  have b := charge W F.d (fun w => (bad w).card) 5 12 wb
  have cap := F.budget (insert q W) sub
  rw [Finset.filter_insert] at cap
  have out : q ∉ W.filter (fun x => F.d x = 4) := fun h => qout (Finset.mem_filter.mp h).1
  have cost : (∑ w ∈ insert q W, (bad w).card) < Q.card := by
    rw [Finset.sum_insert qout,pool]
    by_cases e : F.d q = 4
    · rw [if_pos e,Finset.card_insert_of_notMem out] at cap
      rw [if_pos e] at qb
      omega
    · rw [if_neg e] at cap
      rw [if_neg e] at qb
      omega
  obtain ⟨B,hb,ok⟩ := chooseOutside Q (insert q W) bad cost
  obtain ⟨bu,sz,hit⟩ := (sharedMem _ _ _ _ _).mp hb
  refine ⟨B,bu,sz,?_,?_,?_⟩
  · exact hit.elim (fun h => ⟨p,pp,h⟩) (fun h => ⟨q,qp,h.1⟩)
  · exact hit.elim (fun h => ⟨p,pr,h⟩) (fun h => ⟨t,tr,h.2⟩)
  · intro w hw off
    by_cases wp : w = p
    · subst w
      have pos := degPos G p t B (hit.resolve_left off).2 ep
      rw [sp]
      change 2 ≤ 1 + _
      omega
    by_cases wt : w = t
    · subst w
      have pos := degPos G t p B (hit.resolve_right (fun h => off h.2)) et
      rw [st]
      change 2 ≤ 1 + _
      omega
    have inside : w ∈ insert q W := by
      by_cases wq : w = q
      · exact Finset.mem_insert.mpr (Or.inl wq)
      · simp [W,wp,wt,wq,hw]
    exact le_of_not_gt (fun h => ok w inside (Finset.mem_filter.mpr ⟨hb,off,h⟩))

#print axioms Formal384b.H12Two.sharedQ
#print axioms Formal384b.H12Two.shared
end Formal384b.H12Two
