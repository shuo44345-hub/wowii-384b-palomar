module

public import HAnchorCountsDec12
public import H11StrictCentersDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

/-- A two-center estimate permitting one or both centers to sit
outside the pool. -/
theorem sparsePool (G : Graph n) (N A D : Nodes n) (dis : Disjoint N A)
    (wide : 2 ≤ N.card) (few : D.card ≤ 2) (thin : ∀ x ∈ N, x ∉ D → Thin G A x) :
    edgeCount G N + 1 ≤ N.card := by
  have sub : D ∩ N ⊆ N := Finset.inter_subset_right
  have c : (D ∩ N).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans few
  obtain ⟨K,extd,ins,size⟩ := Finset.exists_subsuperset_card_eq sub c wide
  have Z : Centers G A N K := by
    refine ⟨dis,ins,size,?_⟩
    intro x hx
    obtain ⟨xn,xk⟩ := Finset.mem_sdiff.mp hx
    exact thin x xn (fun xd => xk (extd (Finset.mem_inter.mpr ⟨xd,xn⟩)))
  exact Z.budget

namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem stable (zero : (flimsy G B A (anchors G {p,q} B)).card = 0) :
    S.T ⊆ S.X := by
  intro z zt
  by_contra out
  have h : z ∈ flimsy G B A (anchors G {p,q} B) := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨S.tb zt,out⟩,(Finset.mem_filter.mp zt).2⟩
  rw [Finset.card_eq_zero.mp zero] at h
  exact Finset.notMem_empty _ h

theorem quiet (zero : (flimsy G A B {p,q}).card = 0)
    (z : Fin n) (zb : z ∈ B) (zx : z ∉ S.X) : Thin G A z := by
  apply S.thinB z zb zx
  rw [Finset.card_eq_zero.mp zero]
  simp

theorem bSparse (zero : (flimsy G A B {p,q}).card = 0)
    (N : Nodes n) (sub : N ⊆ B) (wide : 2 ≤ N.card) :
    edgeCount G N + 1 ≤ N.card :=
  sparsePool G N A S.X (S.cut.apart.symm.mono sub (Finset.Subset.refl _)) wide
    (S.x_le_l.trans S.lSize) (fun z hz => S.quiet zero z (sub hz))

theorem aSparse (few : S.E.card ≤ S.L.card) :
    edgeCount G (A \ S.L) + 1 ≤ (A \ S.L).card := by
  let P : Nodes n := {p,q}
  have lp : S.L ⊆ P := Finset.filter_subset _ _
  have left : (P \ S.L).card + S.L.card = P.card :=
    Finset.card_sdiff_add_card_eq_card lp
  have two : P.card = 2 := by simp [P,S.ne]
  have size := Finset.card_sdiff_add_card_eq_card S.la
  rw [S.aSize] at size
  have m6 := S.width
  have le := S.lSize
  have cap := Finset.card_union_le (P \ S.L) S.E
  apply sparsePool G _ B ((P \ S.L) ∪ S.E)
    (S.cut.apart.mono Finset.sdiff_subset (Finset.Subset.refl _)) (by omega) (by omega)
  intro x hx outside
  obtain ⟨xa,xl⟩ := Finset.mem_sdiff.mp hx
  exact S.a_thin x xa (fun xp => outside (Finset.mem_union.mpr
    (Or.inl (Finset.mem_sdiff.mpr ⟨xp,xl⟩)))) (fun xe => outside (Finset.mem_union.mpr (Or.inr xe)))

theorem aBound (zero : (flimsy G A B {p,q}).card = 0) (small : S.T.card ≤ 4)
    (x : Fin n) (xa : x ∈ A) (pin : x ∉ ({p,q} : Nodes n)) (xe : x ∉ S.E) :
    G.trianglesAt x + 2*S.T.card + 1 ≤ 2*m := by
  have m6 := S.width
  have size := Finset.card_sdiff_add_card_eq_card S.tb
  rw [S.bSize] at size
  have le := (S.a_pool x xa pin xe).bound
  have edges := S.bSparse zero (B \ S.T) Finset.sdiff_subset (by omega)
  omega

theorem bBound (zero : (flimsy G A B {p,q}).card = 0)
    (few : S.E.card ≤ S.L.card) (z : Fin n) (zb : z ∈ B) (zx : z ∉ S.X) :
    G.trianglesAt z + 2*S.L.card ≤ 2*m+1 := by
  have size := Finset.card_sdiff_add_card_eq_card S.la
  rw [S.aSize] at size
  have le := (S.b_pool z zb zx (S.quiet zero z zb zx)).bound
  have edges := S.aSparse few
  omega

end Solo
#print axioms sparsePool
#print axioms Solo.aSparse
#print axioms Solo.aBound
#print axioms Solo.bBound
end Formal384b.Anchored
