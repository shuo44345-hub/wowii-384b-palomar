module

public import HAnchorMixedLinkDec12
public import HAnchorMixedIntruderDec12
public import HAnchorMixedCapDec12

@[expose] public section

/-! The mate lies on an isolated edge of B. There are just two B
    vertices outside that edge and x's two opposite contacts. -/

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

def Y6 : Nodes n := (B \ {y,z}) \ D.K

include D

theorem mateYB : D.Y6 ⊆ B := Finset.sdiff_subset.trans Finset.sdiff_subset

theorem mateKO (zv : z ∈ D.V) : D.K ⊆ B \ {y,z} := by
  intro b bk
  refine Finset.mem_sdiff.mpr ⟨D.kB bk,?_⟩
  rw [Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl)
  · exact (Finset.mem_sdiff.mp D.yV).2 bk
  · exact (Finset.mem_sdiff.mp zv).2 bk

theorem mateYSize (small : m = 6) (zv : z ∈ D.V) : D.Y6.card = 2 := by
  have sub : ({y,z} : Nodes n) ⊆ B :=
    Finset.insert_subset D.yB (Finset.singleton_subset_iff.mpr D.zB)
  unfold Y6
  rw [Finset.card_sdiff_of_subset (D.mateKO zv),Finset.card_sdiff_of_subset sub,
      D.kSize,D.toSolo.bSize,small]
  simp [edgeNe G D.yz]

theorem mateYV {b} (by6 : b ∈ D.Y6) (off : b ∉ D.toSolo.X) : b ∈ D.V :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨D.mateYB by6,off⟩,(Finset.mem_sdiff.mp by6).2⟩

theorem mateZOnly (zv : z ∈ D.V) {b} (bb : b ∈ B) (zb : G.adj z b = true) :
    b = y :=
  D.vThin zv b y zb ((G.symm _ _).trans D.yz)
    (D.cut.toRule.swap.out bb) (D.cut.toRule.swap.out D.yB)

theorem mateYOnly {b} (bb : b ∈ B) (yb : G.adj y b = true) : b = z := by
  have h : b ∈ nbr G B y := Finset.mem_filter.mpr ⟨bb,yb⟩
  rwa [D.by',Finset.mem_singleton] at h

theorem mateZA (zv : z ∈ D.V) {a} (au : a ∈ D.U) (za : G.adj z a = true) :
    ∃ w ∈ A, G.adj z w = true ∧ G.adj a w = true := by
  obtain ⟨w,zw,aw⟩ := D.C.paid z a za
  have hi := D.toSolo.highOnly (D.toSolo.bHigh D.zB) (D.toSolo.bOff D.zB) w zw
  rw [←D.cut.cover] at hi
  refine ⟨w,(Finset.mem_union.mp hi).resolve_right ?_,zw,aw⟩
  intro wb
  have eq := D.mateZOnly zv wb zw
  subst w
  exact D.unexposed au D.yT ((G.symm _ _).trans aw)

theorem mateNoZU (zv : z ∈ D.V) (uu : u ∈ D.U) : G.adj z u ≠ true := by
  intro h
  obtain ⟨w,wa,zw,uw⟩ := D.mateZA zv uu h
  have eq := D.uThin uu w x uw ((G.symm _ _).trans D.xu)
    (D.cut.toRule.out wa) (D.cut.toRule.out D.xA)
  subst w
  exact (Finset.mem_sdiff.mp zv).2 (Finset.mem_filter.mpr ⟨D.zB,(G.symm _ _).trans zw⟩)

theorem mateFourA {a} (aa : a ∈ A) (ax : a ≠ x) : 4 ≤ G.trianglesAt a := by
  have ay : a ≠ y := by intro e; subst a; exact D.cut.toRule.out aa D.yB
  exact D.toSolo.heavy a (D.toSolo.aHigh aa)
    (by rw [D.fa,Finset.mem_singleton]; exact ax) (by rw [D.fb,Finset.mem_singleton]; exact ay)

theorem mateFourB {b} (bb : b ∈ B) (by' : b ≠ y) : 4 ≤ G.trianglesAt b := by
  have bx : b ≠ x := by intro e; subst b; exact D.cut.toRule.out D.xA bb
  exact D.toSolo.heavy b (D.toSolo.bHigh bb)
    (by rw [D.fa,Finset.mem_singleton]; exact bx) (by rw [D.fb,Finset.mem_singleton]; exact by')

theorem mateDegree {a} (aa : a ∈ A) (ax : a ≠ x) : 4 ≤ G.degree a := by
  have hi := D.mateFourA aa ax
  have h := G.two_mul_trianglesAt_le_degree_product a
  by_contra low
  have cap := Nat.mul_le_mul (show G.degree a ≤ 3 by omega) (show G.degree a-1 ≤ 2 by omega)
  omega

#print axioms mateYSize
#print axioms mateNoZU
#print axioms mateDegree

end Frame
end Formal384b.Anchored.Mixed
