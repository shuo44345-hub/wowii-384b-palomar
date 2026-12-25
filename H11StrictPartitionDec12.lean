module

public import H11ReserveDec12
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! A direct strict-cut lemma for ten specified vertices in an arbitrary
ambient graph. All degrees and all triangle ranks refer to that graph. -/
namespace Formal384b.H11Strict
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n}
abbrev Nodes (n : Nat) := Finset (Fin n)
variable {U A B : Nodes n}

structure Ten (G : Graph n) (U : Nodes n) : Prop where
  size : U.card = 10
  inj : Set.InjOn G.trianglesAt (↑U : Set (Fin n))
  low : ∀ v ∈ U, 2 ≤ G.trianglesAt v

def off (G : Graph n) (S : Nodes n) (x : Fin n) : Nat :=
  degreeOn G (Finset.univ \ S) x

def Small (G : Graph n) (U : Nodes n) : Prop :=
  ∀ T ⊆ U, (∀ x ∈ T, 2 ≤ off G T x) → T.card ≤ 5

structure Counter (G : Graph n) (A B : Nodes n) : Prop where
  ten : Ten G (A ∪ B)
  apart : Disjoint A B
  small : Small G (A ∪ B)
  least : ∀ X Y : Nodes n, Disjoint X Y → X ∪ Y = A ∪ B →
    edgeCount G A + edgeCount G B ≤ edgeCount G X + edgeCount G Y

theorem build (T : Ten G U) (no : Small G U) :
    ∃ A B : Nodes n, Counter G A B := by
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

theorem degreeMono (G : Graph n) {X Y : Nodes n} (sub : X ⊆ Y) (v : Fin n) :
    degreeOn G X v ≤ degreeOn G Y v := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨sub h,e⟩

theorem degreeSum (G : Graph n) (X Y : Nodes n) (dis : Disjoint X Y) (v : Fin n) :
    degreeOn G (X ∪ Y) v = degreeOn G X v + degreeOn G Y v := by
  unfold degreeOn
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem degreeAll (G : Graph n) (x : Fin n) : degreeOn G Finset.univ x = G.degree x := by
  have nd : (G.neighbors x).Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have eq : (G.neighbors x).toFinset = nbr G Finset.univ x := by
    ext y
    simp [Graph.neighbors,nbr]
  rw [G.degree_eq_neighbors_length,←List.toFinset_card_of_nodup nd,eq]
  rfl

theorem degreeOff (G : Graph n) (X : Nodes n) (v : Fin n) :
    degreeOn G X v + off G X v = G.degree v := by
  unfold off
  rw [← degreeSum G _ _ Finset.disjoint_sdiff,Finset.union_sdiff_of_subset
    (Finset.subset_univ X),degreeAll]

theorem edgeErase (G : Graph n) {X : Nodes n} {x : Fin n} (hx : x ∈ X) :
    edgeCount G X = edgeCount G (X.erase x) + degreeOn G X x := by
  have eq : nbr G (X.erase x) x = nbr G X x := by
    ext y
    simp only [nbr,Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(edgeNe G h.2).symm,h.1⟩,h.2⟩⟩
  have t := edgeInsert G (X.erase x) x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hx] at t
  change _ = _ + (nbr G (X.erase x) x).card at t
  rwa [eq] at t

namespace Counter
variable (C : Counter G A B)
include C

theorem swap : Counter G B A := by
  refine ⟨by rw [Finset.union_comm]; exact C.ten,C.apart.symm,
    by rw [Finset.union_comm]; exact C.small,?_⟩
  intro X Y dis cov
  rw [Nat.add_comm]
  exact C.least X Y dis (cov.trans (Finset.union_comm _ _))

theorem leftHigh (x : Fin n) (xa : x ∈ A) : 3 ≤ G.degree x := by
  have lo := C.ten.low x (Finset.mem_union.mpr (Or.inl xa))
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

theorem five : A.card = 5 := by
  have hi := C.small A Finset.subset_union_left C.safe
  have hi' := C.swap.small B Finset.subset_union_left C.swap.safe
  have eq := C.ten.size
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
  have D : Counter G (A.erase x) (insert x B) := by
    refine ⟨by rw [cov]; exact C.ten,dis,by rw [cov]; exact C.small,?_⟩
    intro X Y xy h
    rw [same]
    exact C.least X Y xy (h.trans cov)
  have eq := D.five
  rw [Finset.card_erase_of_mem xa,C.five] at eq
  omega

end Counter
#print axioms build
#print axioms Counter.strict
end Formal384b.H11Strict
