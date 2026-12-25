module

public import H11StrictRankDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n : Nat} {G : Graph n} {A B : Nodes n}

/-- Exactly two actual guards when the current color is omitted. -/
def fragile (G : Graph n) (A : Nodes n) : Nodes n := A.filter (fun x => off G A x = 2)

theorem fragIn (G : Graph n) (A : Nodes n) : fragile G A ⊆ A := Finset.filter_subset _ _

namespace Counter
variable (C : Counter G A B)
include C

theorem leftIn {x : Fin n} (xa : x ∈ A) : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl xa)

theorem rightIn {x : Fin n} (xb : x ∈ B) : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inr xb)

theorem ranks {x y : Fin n} (xa : x ∈ A) (ya : y ∈ A) (e : G.trianglesAt x = G.trianglesAt y) :
    x = y := C.ten.inj (C.leftIn xa) (C.leftIn ya) e

theorem cap (X : Nodes n) (t : Nat) (sub : X ⊆ A ∪ B)
    (bound : ∀ x ∈ X, G.trianglesAt x ≤ t + 1) : X.card ≤ t :=
  rankCapacity G _ X t C.ten.inj C.ten.low sub bound

theorem shape (x : Fin n) (f : x ∈ fragile G A) :
    degreeOn G A x = 1 ∧ degreeOn G B x = 2 ∧ G.degree x = 3 ∧ G.trianglesAt x ≤ 3 := by
  obtain ⟨xa,two⟩ := Finset.mem_filter.mp f
  have high := C.leftHigh x xa
  have lt := C.strict x xa
  have le := C.cross x
  have eq := degreeOff G A x
  have d : G.degree x = 3 := by omega
  have prod := G.two_mul_trianglesAt_le_degree_product x
  rw [d] at prod
  omega

theorem joint :
    (fragile G A ∪ fragile G B).card = (fragile G A).card + (fragile G B).card :=
  Finset.card_union_of_disjoint (C.apart.mono (fragIn G A) (fragIn G B))

theorem few : (fragile G A).card + (fragile G B).card ≤ 2 := by
  rw [← C.joint]
  apply C.cap _ 2 (Finset.union_subset_union (fragIn G A) (fragIn G B))
  intro x hx
  rcases Finset.mem_union.mp hx with left | right
  · exact (C.shape x left).2.2.2
  · exact (C.swap.shape x right).2.2.2

theorem fourth (two : (fragile G A).card + (fragile G B).card = 2)
    (x : Fin n) (xa : x ∈ A) (notFragile : x ∉ fragile G A) : 4 ≤ G.trianglesAt x := by
  have out : x ∉ fragile G A ∪ fragile G B := by
    intro h
    exact (Finset.mem_union.mp h).elim notFragile (fun f => C.outside xa (fragIn G B f))
  by_contra small
  have sub : insert x (fragile G A ∪ fragile G B) ⊆ A ∪ B := by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | h
    · exact eq.symm ▸ C.leftIn xa
    · exact Finset.union_subset_union (fragIn G A) (fragIn G B) h
  have bad := C.cap _ 2 sub (by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | h
    · subst y; omega
    rcases Finset.mem_union.mp h with f | f
    · exact (C.shape y f).2.2.2
    · exact (C.swap.shape y f).2.2.2)
  rw [Finset.card_insert_of_notMem out,C.joint,two] at bad
  omega

/-- Adding x to the opposite omitted color is legal unless x lacks
its own pair of guards or one affected vertex had exactly two guards. -/
theorem thin (x : Fin n) (xa : x ∈ A)
    (clear : ∀ y ∈ fragile G B, G.adj y x ≠ true) : Thin G B x := by
  apply (thinOff G B x).mpr
  by_contra huge
  have xb := C.outside xa
  have sub : insert x B ⊆ A ∪ B := by
    intro y hy
    rcases Finset.mem_insert.mp hy with e | yb
    · subst y; exact C.leftIn xa
    · exact C.rightIn yb
  have ok (y : Fin n) (h : y ∈ insert x B) : 2 ≤ off G (insert x B) y := by
    have eq := degreeOff G (insert x B) y
    rw [degreeAdd G B x y xb] at eq
    have eq' := degreeOff G B y
    rcases Finset.mem_insert.mp h with hxy | yb
    · subst y
      have empty := bitOff G x x (by simp [G.loopless])
      omega
    have safe := C.swap.safe y yb
    by_cases two : off G B y = 2
    · have no := bitOff G y x (clear y (Finset.mem_filter.mpr ⟨yb,two⟩))
      omega
    · have cap := bitLe G y x
      omega
  have impossible := C.small _ sub ok
  rw [Finset.card_insert_of_notMem xb,C.swap.five] at impossible
  omega

theorem allThin (none : (fragile G B).card = 0) (x : Fin n) (xa : x ∈ A) : Thin G B x := by
  apply C.thin x xa
  rw [Finset.card_eq_zero.mp none]
  simp

theorem matching (none : (fragile G B).card = 0) : edgeCount G A ≤ 2 := by
  have row (x : Fin n) (xa : x ∈ A) : degreeOn G A x ≤ 1 :=
    (C.allThin none x xa).internal C.apart
  have le := Finset.sum_le_sum row
  have sz : (∑ _ ∈ A, (1:Nat)) = 5 := by simp [C.five]
  rw [twiceEdges,sz] at le
  omega

end Counter
#print axioms Counter.few
#print axioms Counter.fourth
#print axioms Counter.thin
end Formal384b.H11Strict
