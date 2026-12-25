module

public import HEvenSameTrialDec12

@[expose] public section

namespace Formal384b.H11Strict.Even.Same
open H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {a c u v : Fin n}
variable (S : Same m G A B a c u v)
include S

theorem spareSize : (spare G B a c).card = m-4 := by
  have sub : nbr G B a ∪ nbr G B c ⊆ B :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold spare
  rw [Finset.card_sdiff_of_subset sub,Finset.card_union_of_disjoint S.separate,
    S.centerSizeA,S.centerSizeC,S.C.swap.size]

theorem quietA : edgeCount G (A \ {a,c}) ≤ (m-4)/2 := by
  have ce : c ∈ A.erase a := Finset.mem_erase.mpr ⟨S.ac.symm,S.ca⟩
  have eq : A \ {a,c} = (A.erase a).erase c := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
    simp only [ne_eq,not_or,and_assoc,and_left_comm,and_comm]
  have d := degreeAdd G (A.erase a) a c (Finset.notMem_erase _ _)
  rw [Finset.insert_erase S.aa,bitOff _ _ _ S.noCA,(S.C.shape c S.fc).1] at d
  have h := S.C.matching S.none
  rw [edgeErase G S.aa,edgeErase G ce,(S.C.shape a S.fa).1] at h
  rw [eq]
  omega

theorem untouched {y : Fin n} (hy : y ∈ spare G B a c) :
    Thin G A y ∧ Thin G (A \ {a,c}) y := by
  obtain ⟨yb,out⟩ := Finset.mem_sdiff.mp hy
  have clear (t : Fin n) (ht : t ∈ fragile G A) : G.adj t y ≠ true := by
    intro e
    apply out
    rw [S.left,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with h | h
    · subst t; exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨yb,e⟩))
    · subst t; exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨yb,e⟩))
  have thin := S.C.swap.thin y yb clear
  refine ⟨thin,thin.restrict ?_⟩
  intro t ta yt
  exact Finset.mem_sdiff.mpr ⟨ta,fun h => clear t (by rw [S.left]; exact h) ((G.symm _ _).trans yt)⟩

theorem spareRank {y : Fin n} (hy : y ∈ spare G B a c) :
    G.trianglesAt y ≤ (m-4)+2+(m-4)/2 := by
  have sub : ({a,c} : Nodes n) ⊆ A := Finset.insert_subset S.aa (Finset.singleton_subset_iff.mpr S.ca)
  have cap := (S.untouched hy).2.bound
  have sz : ({a,c} : Nodes n).card = 2 := by simp [S.ac]
  rw [Finset.card_sdiff_of_subset sub,sz,S.C.size] at cap
  have e := S.quietA
  omega

theorem spareEdges : edgeCount G (spare G B a c) ≤ (m-4)/2 := by
  have sub : spare G B a c ⊆ B := Finset.sdiff_subset
  have dis := S.C.apart.symm.mono sub (Finset.Subset.refl _)
  have row (x : Fin n) (hx : x ∈ spare G B a c) : degreeOn G (spare G B a c) x ≤ 1 :=
    (S.untouched hx).1.internal dis
  have cap := Finset.sum_le_sum row
  have sz : (∑ _ ∈ spare G B a c, (1:Nat)) = m-4 := by simp [S.spareSize]
  rw [twiceEdges,sz] at cap
  omega

theorem onePair (K : Nodes n) (kb : K ⊆ B) (two : K.card = 2) :
    edgeCount G (spare G B a c ∪ K) ≤ (m-4) + 1 := by
  let N := spare G B a c ∪ K
  have sub : N ⊆ B := Finset.union_subset Finset.sdiff_subset kb
  have Z : Centers G A N K := by
    refine ⟨S.C.apart.symm.mono sub (Finset.Subset.refl _),Finset.subset_union_right,two,?_⟩
    intro y hy
    obtain ⟨yn,out⟩ := Finset.mem_sdiff.mp hy
    exact (S.untouched ((Finset.mem_union.mp yn).resolve_right out)).1
  have cap := Z.budget
  have size := Finset.card_union_le (spare G B a c) K
  rw [S.spareSize,two] at size
  unfold N at cap
  omega

#print axioms spareRank
#print axioms onePair
end Formal384b.H11Strict.Even.Same
