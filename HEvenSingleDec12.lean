module

public import HEvenFragileDec12

@[expose] public section

namespace Formal384b.H11Strict.Even.Counter
open H11Rank H11SinglePendant
variable {n m : Nat} {G : Graph n} {A B : Nodes n} (C : Counter m G A B)
include C

theorem noZero (left : (fragile G A).card = 0) (right : (fragile G B).card = 0) : False := by
  have width := C.pack.width
  have cap := C.cap (A ∪ B) (2*m-2) (Finset.Subset.refl _) (by
    intro x hx
    rcases Finset.mem_union.mp hx with xa | xb
    · have le := (C.allThin right x xa).bound
      have m := C.swap.matching left
      rw [C.swap.size] at le
      omega
    · have le := (C.swap.allThin left x xb).bound
      have m := C.matching right
      rw [C.size] at le
      omega)
  rw [C.pack.size] at cap
  omega

theorem oneCenter {a : Fin n} (left : fragile G A = {a}) :
    Centers G A B (nbr G B a) := by
  have fa : a ∈ fragile G A := by rw [left]; simp
  refine ⟨C.apart.symm,Finset.filter_subset _ _,(C.shape a fa).2.1,?_⟩
  intro v hv
  obtain ⟨vb,out⟩ := Finset.mem_sdiff.mp hv
  apply C.swap.thin v vb
  intro y hy edge
  rw [left] at hy
  have ya := Finset.mem_singleton.mp hy
  subst y
  exact out (Finset.mem_filter.mpr ⟨vb,edge⟩)

/-- Rank 2m−1 would make adjacent twins, since N has at least
one non-center spending its unique exceptional edge on a center. -/
theorem avoidTop {D : Nodes n} (Z : Centers G A B D) (right : (fragile G B).card = 0)
    (x : Fin n) (xa : x ∈ A) : G.trianglesAt x ≤ 2*m-2 := by
  have width := C.pack.width
  have thin := C.allThin right x xa
  have b := thin.bound
  have cap := Z.budget
  have n := C.swap.size
  by_contra large
  have eq : G.trianglesAt x = edgeCount G B + B.card := by omega
  obtain ⟨z,full⟩ := thin.tight (by omega) eq
  have za := Z.forceSide (by omega) (by omega) full
  have same := (C.allThin right z za).twin (C.outside xa) full
  exact edgeNe G full.edge (C.ranks xa za (eq.trans same.symm))

theorem noOne (left : (fragile G A).card = 1) (right : (fragile G B).card = 0) : False := by
  obtain ⟨a,only⟩ := Finset.card_eq_one.mp left
  have Z := C.oneCenter only
  let R := B \ nbr G B a
  have sub : A ∪ R ⊆ A ∪ B := Finset.union_subset_union (Finset.Subset.refl _) Finset.sdiff_subset
  have width := C.pack.width
  have cap := C.cap (A ∪ R) (2*m-3) sub (by
    intro x hx
    rcases Finset.mem_union.mp hx with xa | xr
    · have bound := C.avoidTop Z right x xa
      omega
    · have le := (Z.thin x xr).bound
      have m := C.matching right
      rw [C.size] at le
      omega)
  have dis : Disjoint A R := C.apart.mono (Finset.Subset.refl _) Finset.sdiff_subset
  rw [Finset.card_union_of_disjoint dis,C.size] at cap
  have size : R.card + 2 = B.card := Z.size
  rw [C.swap.size] at size
  omega

#print axioms noZero
#print axioms noOne
end Formal384b.H11Strict.Even.Counter
