module

public import HAnchorReverseDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B C : Nodes n} {t p q x u y z : Fin n}

/-- A degree-three site with one same-side mate, viewed from either side. -/
structure Fan (G : Graph n) (A B C : Nodes n) (x u : Fin n) : Prop where
  inside : x ∈ A
  mate : nbr G A x = {u}
  cross : C = nbr G B x
  size : C.card = 2
  total : ∀ w, G.adj x w = true → w ∈ A ∪ B
  paid : ∀ r ∈ C, ∃ w, G.adj x w = true ∧ G.adj r w = true

structure Profile (G : Graph n) (A C : Nodes n) (x u a : Fin n) : Prop where
  ne : x ≠ a
  diff : u ≠ a
  low : ∀ r ∈ C, degreeOn G A r = 3
  rows : ∀ r ∈ C, nbr G A r = {x,u,a}
  apart : ∀ r ∈ C, ∀ s ∈ C, G.adj r s ≠ true

namespace Fan
variable (F : Fan G A B C x u)
include F

theorem uA : u ∈ A ∧ G.adj x u = true :=
  Finset.mem_filter.mp (show u ∈ nbr G A x by rw [F.mate]; simp)

theorem center (r) : r ∈ C ↔ r ∈ B ∧ G.adj x r = true := by rw [F.cross]; exact Finset.mem_filter

theorem pair {r s} (rc : r ∈ C) (sc : s ∈ C) (ne : s ≠ r) : C = {s,r} := by
  symm
  exact Finset.eq_of_subset_of_card_le
    (Finset.insert_subset sc (Finset.singleton_subset_iff.mpr rc))
    (by rw [F.size]; simp [ne])

theorem sole {r w} (rc : r ∈ C) (miss : ∀ i ∈ C, G.adj r i ≠ true)
    (xw : G.adj x w = true) (rw' : G.adj r w = true) : w = u := by
  rcases Finset.mem_union.mp (F.total w xw) with wa|wb
  · have hit : w ∈ nbr G A x := Finset.mem_filter.mpr ⟨wa,xw⟩
    rwa [F.mate,Finset.mem_singleton] at hit
  exact False.elim (miss w ((F.center w).mpr ⟨wb,xw⟩) rw')

theorem both {r s} (rc : r ∈ C) (sc : s ∈ C) (ne : s ≠ r) (no : G.adj s r ≠ true) :
    ∀ i ∈ C, ∀ j ∈ C, G.adj i j ≠ true := by
  intro i hi j hj
  rw [F.pair rc sc ne] at hi hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · simp [G.loopless]
  · exact no
  · exact fun h => no ((G.symm _ _).trans h)
  · simp [G.loopless]

theorem shared {r} (rc : r ∈ C) (miss : ∀ i ∈ C, G.adj r i ≠ true) : G.adj r u = true := by
  obtain ⟨w,xw,rw'⟩ := F.paid r rc
  exact F.sole rc miss xw rw' ▸ rw'

theorem lock {a} (aa : a ∈ A) (ax : a ≠ x) (au : a ≠ u)
    (touch : ∃ r ∈ C, G.adj r a = true)
    (swap : ∀ r ∈ C, G.adj r a = true → ∃ s ∈ C, s ≠ r ∧ G.adj s r ≠ true ∧
      degreeOn G A s ≤ 3 ∧ G.adj s a = true) : Profile G A C x u a := by
  obtain ⟨r,rc,ra⟩ := touch
  obtain ⟨s,sc,sr,no,ds,sa⟩ := swap r rc ra
  obtain ⟨w,wc,ws,_,dw,wa⟩ := swap s sc sa
  have both := F.both rc sc sr no
  have pair := F.pair rc sc sr
  rw [pair] at wc
  have wr := Finset.mem_singleton.mp ((Finset.mem_insert.mp wc).resolve_left ws)
  subst w
  have all (i) (ic : i ∈ C) : degreeOn G A i ≤ 3 ∧ G.adj i a = true := by
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at ic
    rcases ic with e|e
    · subst i; exact ⟨ds,sa⟩
    subst i; exact ⟨dw,wa⟩
  have card : ({x,u,a} : Nodes n).card = 3 := by simp [edgeNe G F.uA.2,ax.symm,au.symm]
  have rows (i) (ic : i ∈ C) : nbr G A i = {x,u,a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset
        (Finset.mem_filter.mpr ⟨F.inside,(G.symm _ _).trans ((F.center _).mp ic).2⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨F.uA.1,F.shared ic (both i ic)⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨aa,(all i ic).2⟩)))
    rw [card]
    exact (all i ic).1
  refine ⟨ax.symm,au.symm,?_,rows,both⟩
  intro i ic
  change (nbr G A i).card = 3
  rw [rows i ic,card]

theorem unique {a b} (ha : Profile G A C x u a) (hb : Profile G A C x u b) : a = b := by
  obtain ⟨r,rc⟩ := Finset.card_pos.mp (show 0 < C.card by rw [F.size]; decide)
  have hit : a ∈ nbr G A r := by rw [ha.rows r rc]; simp
  rw [hb.rows r rc] at hit
  simpa [ha.ne.symm,ha.diff.symm] using hit

theorem cheap {a} (ha : Profile G A C x u a) {r} (rc : r ∈ C)
    (low : G.degree r ≤ 5) : G.trianglesAt r ≤ 7 := by
  let N := nbr G Finset.univ r
  have xn : x ∈ N := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(G.symm _ _).trans ((F.center _).mp rc).2⟩
  have deg : N.card ≤ 5 := by
    change degreeOn G Finset.univ r ≤ 5
    rwa [degreeAll]
  have rest := edgeBound G (N.erase x)
  rw [Finset.card_erase_of_mem xn] at rest
  have cap := Nat.mul_le_mul (show N.card-1 ≤ 4 by omega) (show N.card-1-1 ≤ 3 by omega)
  have uniq : nbr G N x ⊆ ({u} : Nodes n) := by
    intro w hw
    obtain ⟨wn,xw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_singleton.mpr (F.sole rc (ha.apart r rc) xw (Finset.mem_filter.mp wn).2)
  have one : degreeOn G N x ≤ 1 :=
    (Finset.card_le_card uniq).trans (Finset.card_singleton u).le
  rw [trueRank]
  change edgeCount G N ≤ 7
  rw [edgeErase G xn]
  omega

end Fan
#print axioms Fan.lock
#print axioms Fan.cheap
end Formal384b.Anchored.Mixed
