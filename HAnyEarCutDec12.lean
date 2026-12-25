module

public import H11StrictFragileDec12
public import H11CarriersDec12

@[expose] public section

/-! A strict maximum cut on all high vertices other than the two
ends of a low triangle. We do not assume that their ranks are distinct,
or that a fixed number of free vertices is present. -/
namespace Formal384b.FreeEar
open H11Rank (degreeOn nbr edgeCount edgeInsert)
open H11SinglePendant (edgeNe)
open H11SinglePendant.Cycle
open H11Strict (Nodes off fragile fragIn degreeMono degreeOff edgeErase Thin thinOff)
variable {n : Nat} {G : Graph n} {U A B : Nodes n}

def Short (G : Graph n) (U : Nodes n) : Prop :=
  ∀ S ⊆ U, (∀ x ∈ S, 2 ≤ off G S x) → 2*S.card ≤ U.card

structure Pair (G : Graph n) (A B : Nodes n) : Prop where
  floor : ∀ x ∈ A ∪ B, 2 ≤ G.trianglesAt x
  apart : Disjoint A B
  short : Short G (A ∪ B)
  least : ∀ X Y : Nodes n, Disjoint X Y → X ∪ Y = A ∪ B →
    edgeCount G A + edgeCount G B ≤ edgeCount G X + edgeCount G Y

theorem build (floor : ∀ x ∈ U, 2 ≤ G.trianglesAt x) (no : Short G U) :
    ∃ A B : Nodes n, A ∪ B = U ∧ Pair G A B := by
  have seed : U.powerset.Nonempty := ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨A,au,best⟩ := Finset.exists_min_image U.powerset
    (fun X => edgeCount G X + edgeCount G (U \ X)) seed
  have eq := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp au)
  refine ⟨A,U \ A,eq,⟨by rw [eq]; exact floor,Finset.disjoint_sdiff,by rw [eq]; exact no,?_⟩⟩
  intro X Y dis union
  have cover := union.trans eq
  have sub : X ⊆ U := by rw [← cover]; exact Finset.subset_union_left
  have cmp := best X (Finset.mem_powerset.mpr sub)
  have diff : U \ X = Y := by rw [← cover,Finset.union_sdiff_cancel_left dis]
  rwa [diff] at cmp


namespace Pair
variable (C : Pair G A B)
include C

theorem swap : Pair G B A := by
  refine ⟨by rw [Finset.union_comm]; exact C.floor,C.apart.symm,
    by rw [Finset.union_comm]; exact C.short,?_⟩
  intro X Y dis cov
  rw [Nat.add_comm]
  exact C.least X Y dis (cov.trans (Finset.union_comm _ _))

theorem leftHigh (x : Fin n) (xa : x ∈ A) : 3 ≤ G.degree x := by
  have lo := C.floor x (Finset.mem_union.mpr (Or.inl xa))
  have prod := G.two_mul_trianglesAt_le_degree_product x
  by_contra bad
  have z := Nat.mul_le_mul (show G.degree x ≤ 2 by omega) (show G.degree x-1 ≤ 1 by omega)
  omega

theorem outside {x : Fin n} (xa : x ∈ A) : x ∉ B :=
  fun xb => Finset.disjoint_left.mp C.apart xa xb

theorem cross (x : Fin n) : degreeOn G B x ≤ off G A x :=
  degreeMono G (fun _ yb => Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun ya => C.outside ya yb⟩) x

theorem move (x : Fin n) (xa : x ∈ A) :
    Disjoint (A.erase x) (insert x B) ∧ (A.erase x) ∪ insert x B = A ∪ B := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨ne,ya⟩ := Finset.mem_erase.mp hy
    exact (Finset.mem_insert.mp h).elim ne (C.outside ya)
  · ext y
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert]
    by_cases e : y = x
    · subst y; simp [xa]
    · simp [e]

theorem balance (x : Fin n) (xa : x ∈ A) : degreeOn G A x ≤ degreeOn G B x := by
  obtain ⟨dis,cov⟩ := C.move x xa
  have le := C.least _ _ dis cov
  rw [edgeErase G xa,edgeInsert G B x (C.outside xa)] at le
  omega

theorem safe (x : Fin n) (xa : x ∈ A) : 2 ≤ off G A x := by
  have eq := degreeOff G A x
  have le := (C.balance x xa).trans (C.cross x)
  have d := C.leftHigh x xa
  omega


theorem size : 2 * A.card = (A ∪ B).card := by
  have left := C.short A Finset.subset_union_left C.safe
  have right := C.swap.short B Finset.subset_union_left C.swap.safe
  rw [Finset.card_union_of_disjoint C.apart] at left ⊢
  rw [Finset.card_union_of_disjoint C.apart.symm] at right
  omega

theorem strict (x : Fin n) (xa : x ∈ A) : degreeOn G A x < degreeOn G B x := by
  have le := C.balance x xa
  by_contra bad
  obtain ⟨dis,cov⟩ := C.move x xa
  have same : edgeCount G (A.erase x) + edgeCount G (insert x B) =
      edgeCount G A + edgeCount G B := by
    rw [edgeInsert G B x (C.outside xa),edgeErase G xa]
    omega
  have D : Pair G (A.erase x) (insert x B) := by
    refine ⟨by rw [cov]; exact C.floor,dis,by rw [cov]; exact C.short,?_⟩
    intro X Y xy h
    rw [same]
    exact C.least X Y xy (h.trans cov)
  have eq := D.size
  rw [Finset.card_erase_of_mem xa,cov] at eq
  have size := C.size
  have pos := Finset.card_pos.mpr ⟨x,xa⟩
  omega


theorem leftIn {x : Fin n} (xa : x ∈ A) : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl xa)

theorem rightIn {x : Fin n} (xb : x ∈ B) : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inr xb)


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
  have impossible := C.short _ sub ok
  rw [Finset.card_insert_of_notMem xb] at impossible
  have eq := C.swap.size
  rw [Finset.union_comm] at eq
  omega


end Pair
#print axioms build
#print axioms Pair.strict
#print axioms Pair.shape
#print axioms Pair.thin
end Formal384b.FreeEar
