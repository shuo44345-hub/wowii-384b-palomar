module

public import Formal384b.TriangleBounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! Bounds for true, untruncated triangle counts.  H and W are sets
of vertices of the original labelled graph; neither is a fresh graph
with arbitrary ranks. The induced graph only deletes external edges. -/
namespace Formal384b.H11Rank

variable {n : Nat}

/-- Saturating the high-count inequality forces the actual high
triangle ranks to be distinct, and neither 0 nor 1. -/
theorem separation (G : Graph n) (H : Finset (Fin n))
    (sat : H.card + 2 ≤ triangleValueCount G)
    (low : ∀ v, v ∉ H → G.degree v ≤ 2) :
    Set.InjOn G.trianglesAt (↑H : Set (Fin n)) ∧
    ∀ v ∈ H, 2 ≤ G.trianglesAt v := by
  let R := H.image G.trianglesAt
  let L := (List.finRange n).map G.trianglesAt
  have cov : (distinctValues L).toFinset ⊆ insert 0 (insert 1 R) := by
    intro t ht
    have inL := (mem_distinctValues t L).mp (List.mem_toFinset.mp ht)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inL
    by_cases hv : v ∈ H
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨v,hv,rfl⟩))))
    · have bound := G.trianglesAt_le_one_of_degree_le_two v (low v hv)
      simp only [Finset.mem_insert]
      omega
  have cmp := Finset.card_le_card cov
  rw [List.toFinset_card_of_nodup (distinctValues_nodup L)] at cmp
  change triangleValueCount G ≤ _ at cmp
  have z := Finset.card_insert_le 0 (insert 1 R)
  have o := Finset.card_insert_le 1 R
  have cap : R.card ≤ H.card := Finset.card_image_le
  have full : R.card = H.card := by omega
  refine ⟨Finset.card_image_iff.mp full,?_⟩
  intro v hv
  have hR : G.trianglesAt v ∈ R := Finset.mem_image.mpr ⟨v,hv,rfl⟩
  by_contra small
  have dich : G.trianglesAt v = 0 ∨ G.trianglesAt v = 1 := by omega
  rcases dich with hz | ho
  · rw [hz] at hR
    have eq := Finset.card_insert_of_mem (Finset.mem_insert.mpr
      (Or.inr hR) : 0 ∈ insert 1 R)
    omega
  · rw [ho] at hR
    have eq := Finset.card_insert_of_mem hR
    omega

def degreeOn (G : Graph n) (H : Finset (Fin n)) (x : Fin n) : Nat :=
  (H.filter (fun y => G.adj x y = true)).card

def induced (G : Graph n) (H : Finset (Fin n)) : Graph n where
  adj x y := if x ∈ H ∧ y ∈ H then G.adj x y else false
  symm x y := by simp only [G.symm x y,and_comm]
  loopless x := by simp [G.loopless]

theorem induced_degree (G : Graph n) (H : Finset (Fin n))
    (x : Fin n) (hx : x ∈ H) :
    (induced G H).degree x = degreeOn G H x := by
  let L := (List.finRange n).filter ((induced G H).adj x)
  change L.length = _
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  rw [← List.toFinset_card_of_nodup nd]
  have eq : L.toFinset = H.filter (fun y => G.adj x y = true) := by
    ext y
    by_cases hy : y ∈ H <;> simp [L,induced,hx,hy]
  rw [eq]
  rfl

/-- The support assertion says only that a real triangle through x
cannot use an external vertex. It permits arbitrary non-triangle edges. -/
def Supported (G : Graph n) (H : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ y z, G.adj x y = true → G.adj x z = true → G.adj y z = true → y ∈ H

theorem actualRank (G : Graph n) (H : Finset (Fin n)) (x : Fin n)
    (hx : x ∈ H) (support : Supported G H x) :
    G.trianglesAt x = (induced G H).trianglesAt x := by
  have point (y z : Fin n) :
      (decide (y.val < z.val) && G.adj x y && G.adj x z && G.adj y z) =
      (decide (y.val < z.val) && (induced G H).adj x y &&
        (induced G H).adj x z && (induced G H).adj y z) := by
    cases a : G.adj x y with
    | false => simp [induced,a]
    | true =>
      cases b : G.adj x z with
      | false => simp [induced,b]
      | true =>
        cases c : G.adj y z with
        | false => simp [induced,c]
        | true =>
          have yh := support y z a b c
          have zh := support z y b a ((G.symm z y).trans c)
          simp [induced,hx,yh,zh,a,b,c]
  unfold Graph.trianglesAt
  simp only [point]

theorem degreeProduct (G : Graph n) (H : Finset (Fin n)) (x : Fin n)
    (hx : x ∈ H) (support : Supported G H x) :
    2 * G.trianglesAt x ≤ degreeOn G H x * (degreeOn G H x - 1) := by
  have h := (induced G H).two_mul_trianglesAt_le_degree_product x
  rw [induced_degree G H x hx,← actualRank G H x hx support] at h
  exact h

theorem rankCapacity (G : Graph n) (H X : Finset (Fin n)) (t : Nat)
    (inj : Set.InjOn G.trianglesAt (↑H : Set (Fin n)))
    (floorRank : ∀ v ∈ H, 2 ≤ G.trianglesAt v)
    (sub : X ⊆ H) (bound : ∀ x ∈ X, G.trianglesAt x ≤ t + 1) :
    X.card ≤ t := by
  let code := fun x => G.trianglesAt x - 2
  have mono : Set.InjOn code (↑X : Set (Fin n)) := by
    intro x hx y hy eq
    have fx := floorRank x (sub hx)
    have fy := floorRank y (sub hy)
    change G.trianglesAt x - 2 = G.trianglesAt y - 2 at eq
    exact inj (sub hx) (sub hy) (by omega)
  have subset : X.image code ⊆ Finset.range t := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have fx := floorRank x (sub hx)
    have bx := bound x hx
    exact Finset.mem_range.mpr (by unfold code; omega)
  have h := Finset.card_le_card subset
  rw [Finset.card_image_of_injOn mono,Finset.card_range] at h
  exact h

/-- At most one actual neighbor in H outside W contributes to any
single request. This statement remains useful for larger anchor sets. -/
theorem singleDegree (G : Graph n) (H W : Finset (Fin n)) (x : Fin n)
    (one : ∃ a, ∀ y ∈ H, G.adj x y = true → y = a ∨ y ∈ W) :
    degreeOn G H x ≤ degreeOn G W x + 1 := by
  obtain ⟨a,ha⟩ := one
  have sub : (H.filter fun y => G.adj x y = true) ⊆
      insert a (W.filter fun y => G.adj x y = true) := by
    intro y hy
    obtain ⟨yh,edge⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_insert.mpr
    exact (ha y yh edge).imp_right (fun yw => Finset.mem_filter.mpr ⟨yw,edge⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- This is a handshake in the physical induced graph on W, obtained
by splitting each actual oriented edge into its two possible orders. -/
theorem handshake (G : Graph n) (W : Finset (Fin n)) :
    ∃ e : Nat, (∑ x ∈ W, degreeOn G W x) = 2 * e := by
  let a := fun x y : Fin n => if x.val < y.val ∧ G.adj x y = true then 1 else 0
  have splitEdge (x y : Fin n) : (if G.adj x y = true then 1 else 0) =
      a x y + a y x := by
    by_cases xy : x.val < y.val
    · have yx : ¬ y.val < x.val := by omega
      simp [a,xy,yx]
    by_cases yx : y.val < x.val
    · simp [a,xy,yx,G.symm y x]
    have eq : x = y := Fin.ext (by omega)
    subst y
    simp [a,G.loopless]
  refine ⟨∑ x ∈ W, ∑ y ∈ W, a x y,?_⟩
  have row (x : Fin n) : degreeOn G W x =
      (∑ y ∈ W, a x y) + (∑ y ∈ W, a y x) := by
    unfold degreeOn
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => splitEdge x y)
  simp only [row,Finset.sum_add_distrib]
  have rev : (∑ x ∈ W, ∑ y ∈ W, a y x) = ∑ x ∈ W, ∑ y ∈ W, a x y :=
    Finset.sum_comm
  rw [rev]
  omega

#print axioms separation
#print axioms degreeProduct
#print axioms rankCapacity
#print axioms handshake
end Formal384b.H11Rank
