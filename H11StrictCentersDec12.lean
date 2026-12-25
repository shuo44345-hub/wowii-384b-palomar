module

public import H11StrictRankDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n : Nat} {G : Graph n} {A N D R : Nodes n}

/-- Charge edges touching R by their ends in R, adding back
the extra copy of the edges internal to R. -/
theorem charges (G : Graph n) (dis : Disjoint D R) :
    edgeCount G (D ∪ R) + edgeCount G R = edgeCount G D +
      ∑ x ∈ R, degreeOn G (D ∪ R) x := by
  have rev : (∑ x ∈ R, ∑ y ∈ D, oriented G y x) =
      ∑ y ∈ D, ∑ x ∈ R, oriented G y x := Finset.sum_comm
  simp only [degreeSum G D R dis,Finset.sum_add_distrib,twiceEdges]
  simp only [edgeCount,Finset.sum_union dis,degreeSplit,Finset.sum_add_distrib]
  omega

/-- In the pool N only the two centers can see more than one vertex
outside A. In particular all other internal degrees in N are at most one. -/
structure Centers (G : Graph n) (A N D : Nodes n) : Prop where
  apart : Disjoint N A
  sub : D ⊆ N
  two : D.card = 2
  thin : ∀ v ∈ N \ D, Thin G A v

namespace Centers
variable (Z : Centers G A N D)
include Z

theorem sum : edgeCount G N + edgeCount G (N \ D) = edgeCount G D +
      ∑ x ∈ N \ D, degreeOn G N x := by
  have dis : Disjoint D (N \ D) := Finset.disjoint_sdiff
  have eq := charges G dis
  rwa [Finset.union_sdiff_of_subset Z.sub] at eq

theorem base : edgeCount G D ≤ 1 := by
  have e := edgeBound G D
  rw [Z.two] at e
  omega

theorem row (v : Fin n) (hv : v ∈ N \ D) : degreeOn G N v ≤ 1 :=
  (Z.thin v hv).internal Z.apart

theorem size : (N \ D).card + 2 = N.card := by
  rw [← Z.two]
  exact Finset.card_sdiff_add_card_eq_card Z.sub

theorem budget : edgeCount G N + 1 ≤ N.card := by
  have sum := Z.sum
  have base := Z.base
  have size := Z.size
  have le := Finset.sum_le_sum Z.row
  have c : (∑ _ ∈ N \ D, (1:Nat)) = (N \ D).card := by simp
  rw [c] at le
  omega

theorem atLimit (eq : edgeCount G N + 1 = N.card) :
    edgeCount G (N \ D) = 0 ∧ ∀ v ∈ N \ D, degreeOn G N v = 1 := by
  have sum := Z.sum
  have base := Z.base
  have size := Z.size
  have le := Finset.sum_le_sum Z.row
  have c : (∑ _ ∈ N \ D, (1:Nat)) = (N \ D).card := by simp
  rw [c] at le
  refine ⟨by omega,?_⟩
  intro v hv
  by_contra bad
  have val := Z.row v hv
  have lt := Finset.sum_lt_sum Z.row ⟨v,hv,by omega⟩
  rw [c] at lt
  omega

theorem noLeafEdge (eq : edgeCount G N + 1 = N.card) (v : Fin n) (hv : v ∈ N \ D)
    (w : Fin n) (hw : w ∈ N \ D) : G.adj v w ≠ true := by
  intro edge
  have le : degreeOn G (N \ D) v ≤ ∑ x ∈ N \ D, degreeOn G (N \ D) x :=
    Finset.single_le_sum (f := degreeOn G (N \ D)) (fun _ _ => Nat.zero_le _) hv
  have pos : 0 < degreeOn G (N \ D) v :=
    Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,edge⟩⟩
  rw [twiceEdges,(Z.atLimit eq).1] at le
  omega

theorem meets (eq : edgeCount G N + 1 = N.card) (v : Fin n) (hv : v ∈ N \ D) :
    ∃ w ∈ D, G.adj v w = true := by
  have pos : 0 < degreeOn G N v := by rw [(Z.atLimit eq).2 v hv]; decide
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  obtain ⟨wn,edge⟩ := Finset.mem_filter.mp hw
  refine ⟨w,?_,edge⟩
  by_contra out
  exact Z.noLeafEdge eq v hv w (Finset.mem_sdiff.mpr ⟨wn,out⟩) edge

theorem forceSide (eq : edgeCount G N + 1 = N.card) (size : 3 ≤ N.card)
    {x z : Fin n} (full : Thin.Full G N x z) : z ∈ A := by
  have le := Z.size
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (N \ D).card by omega)
  obtain ⟨w,wd,vw⟩ := Z.meets eq v hv
  by_contra out
  have wa : w ∉ A := fun h => Finset.disjoint_left.mp Z.apart (Z.sub wd) h
  have vz := (G.symm _ _).trans (full.other _ (Finset.mem_sdiff.mp hv).1)
  have wz := Z.thin v hv w z vw vz wa out
  exact full.out (wz ▸ Z.sub wd)

end Centers
#print axioms Centers.budget
#print axioms Centers.meets
#print axioms Centers.forceSide
end Formal384b.H11Strict
