module

public import H11StrictFinalDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant
variable {n m : Nat} {G : Graph n} {U A B : Nodes n}

structure Pack (m : Nat) (G : Graph n) (U : Nodes n) : Prop where
  width : 5 ≤ m
  size : U.card = 2*m
  inj : Set.InjOn G.trianglesAt (↑U : Set (Fin n))
  low : ∀ v ∈ U, 2 ≤ G.trianglesAt v

def Small (m : Nat) (G : Graph n) (U : Nodes n) : Prop :=
  ∀ T ⊆ U, (∀ x ∈ T, 2 ≤ off G T x) → T.card ≤ m

structure Counter (m : Nat) (G : Graph n) (A B : Nodes n) : Prop where
  pack : Pack m G (A ∪ B)
  apart : Disjoint A B
  small : Small m G (A ∪ B)
  least : ∀ X Y : Nodes n, Disjoint X Y → X ∪ Y = A ∪ B →
    edgeCount G A + edgeCount G B ≤ edgeCount G X + edgeCount G Y

theorem build (T : Pack m G U) (no : Small m G U) :
    ∃ A B : Nodes n, Counter m G A B := by
  have seed : U.powerset.Nonempty := ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨A,au,best⟩ := Finset.exists_min_image U.powerset
    (fun X => edgeCount G X + edgeCount G (U \ X)) seed
  have eq := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp au)
  refine ⟨A,U \ A,by rw [eq]; exact T,Finset.disjoint_sdiff,by rw [eq]; exact no,?_⟩
  intro X Y dis union
  have cover := union.trans eq
  have sub : X ⊆ U := by rw [← cover]; exact Finset.subset_union_left
  have cmp := best X (Finset.mem_powerset.mpr sub)
  have diff : U \ X = Y := by rw [← cover,Finset.union_sdiff_cancel_left dis]
  rwa [diff] at cmp

namespace Counter
variable (C : Counter m G A B)
include C

theorem swap : Counter m G B A := by
  refine ⟨by rw [Finset.union_comm]; exact C.pack,C.apart.symm,
    by rw [Finset.union_comm]; exact C.small,?_⟩
  intro X Y dis cov
  rw [Nat.add_comm]
  exact C.least X Y dis (cov.trans (Finset.union_comm _ _))

theorem leftHigh (x : Fin n) (xa : x ∈ A) : 3 ≤ G.degree x := by
  have lo := C.pack.low x (Finset.mem_union.mpr (Or.inl xa))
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

theorem size : A.card = m := by
  have hi := C.small A Finset.subset_union_left C.safe
  have hi' := C.swap.small B Finset.subset_union_left C.swap.safe
  have eq := C.pack.size
  rw [Finset.card_union_of_disjoint C.apart] at eq
  omega

theorem strict (x : Fin n) (xa : x ∈ A) : degreeOn G A x < degreeOn G B x := by
  have le := C.balance x xa
  by_contra bad
  obtain ⟨dis,cov⟩ := C.move x xa
  have same : edgeCount G (A.erase x) + edgeCount G (insert x B) =
      edgeCount G A + edgeCount G B := by
    rw [edgeInsert G B x (C.outside xa),edgeErase G xa]
    omega
  have D : Counter m G (A.erase x) (insert x B) := by
    refine ⟨by rw [cov]; exact C.pack,dis,by rw [cov]; exact C.small,?_⟩
    intro X Y xy h
    rw [same]
    exact C.least X Y xy (h.trans cov)
  have width := C.pack.width
  have eq := D.size
  rw [Finset.card_erase_of_mem xa,C.size] at eq
  omega

end Counter
#print axioms build
#print axioms Counter.strict
end Formal384b.H11Strict.Even
