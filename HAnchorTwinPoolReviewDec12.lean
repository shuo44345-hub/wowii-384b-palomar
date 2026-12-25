module

public import HAnchorTwinBaseReviewDec12

@[expose] public section
namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)


noncomputable def W (_ : BlueDuo S a c u v) : Nodes n := (B \ S.X) \ {a,c,u,v}
def R : Nodes n := (A \ S.L) \ (F.left.R ∪ F.right.R)
def rest (_ : BlueDuo S a c u v) : Nodes n := S.T \ {a,c}
include F

theorem wInfo (ww : w ∈ F.W) :
    w ∈ B ∧ w ∉ S.X ∧ w ≠ a ∧ w ≠ c ∧ w ≠ u ∧ w ≠ v := by
  simp only [W,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
    not_or,and_assoc] at ww
  exact ww

theorem wB : F.W ⊆ B := fun _ h => (F.wInfo h).1

theorem wMin : m ≤ F.W.card + S.X.card + 4 := by
  have le : (B \ S.X).card ≤ F.W.card + ({a,c,u,v} : Nodes n).card :=
    Finset.card_le_card_sdiff_add_card
  have e := Finset.card_sdiff_add_card_eq_card S.xb
  rw [S.bSize] at e
  have h : ({a,c,u,v} : Nodes n).card ≤ 4 := by
    have i := Finset.card_insert_le a ({c,u,v} : Nodes n)
    have j := Finset.card_insert_le c ({u,v} : Nodes n)
    have k := Finset.card_insert_le u ({v} : Nodes n)
    rw [Finset.card_singleton] at k; omega
  omega

theorem wLeft (ww : w ∈ F.W) : w ∈ F.left.V := by
  obtain ⟨wb,wx,_,_,wu,_⟩ := F.wInfo ww
  exact Finset.mem_erase.mpr ⟨wu,Finset.mem_sdiff.mpr ⟨wb,wx⟩⟩

theorem wRight (ww : w ∈ F.W) : w ∈ F.right.V := by
  obtain ⟨wb,wx,_,_,_,wv⟩ := F.wInfo ww
  exact Finset.mem_erase.mpr ⟨wv,Finset.mem_sdiff.mpr ⟨wb,wx⟩⟩

theorem lSub : F.left.R ⊆ A \ S.L := by
  intro x h
  exact Finset.mem_sdiff.mpr ⟨F.left.ra h,fun xl =>
    F.left.fx (S.light xl F.left.fb (F.left.seen h))⟩

theorem rSub : F.right.R ⊆ A \ S.L := by
  intro x h
  exact Finset.mem_sdiff.mpr ⟨F.right.ra h,fun xl =>
    F.right.fx (S.light xl F.right.fb (F.right.seen h))⟩

theorem subsetA : F.R ⊆ A := fun _ h =>
  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1

theorem rSize : F.R.card + S.L.card + 3 = m := by
  have eq : F.R.card + (F.left.R ∪ F.right.R).card = (A \ S.L).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.union_subset F.lSub F.rSub)
  rw [Finset.card_union_of_disjoint F.dis,F.left.rSize,F.right.rSize] at eq
  have cut := Finset.card_sdiff_add_card_eq_card S.la
  rw [S.aSize] at cut; omega

theorem restAnchor : F.rest ⊆ S.X := by
  intro x h
  obtain ⟨xt,off⟩ := Finset.mem_sdiff.mp h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
  exact F.tight xt off.1 off.2

theorem tSize : F.rest.card + 2 = S.T.card := by
  have sub : ({a,c} : Nodes n) ⊆ S.T :=
    Finset.insert_subset F.left.ft (Finset.singleton_subset_iff.mpr F.right.ft)
  have eq := Finset.card_sdiff_add_card_eq_card sub
  rw [show ({a,c} : Nodes n).card = 2 by simp [F.ac]] at eq
  exact eq

theorem uncovered : (S.E \ (F.left.R ∪ F.right.R)).card ≤ F.rest.card := by
  apply cardByRelation _ _ (fun x z => G.adj z x = true)
  · intro x hx
    obtain ⟨xe,xr⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨_,z,zt,zx⟩ := Finset.mem_filter.mp xe
    refine ⟨z,Finset.mem_sdiff.mpr ⟨zt,?_⟩,zx⟩
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    apply xr
    rcases h with rfl | rfl
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨S.ea xe,zx⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨S.ea xe,zx⟩))
  · intro x hx y hy z zk zx zy
    have xe := (Finset.mem_sdiff.mp hx).1
    have ye := (Finset.mem_sdiff.mp hy).1
    by_contra ne
    exact S.anchorMiss x y z (Finset.mem_sdiff.mp (S.ep xe)).2
      (Finset.mem_sdiff.mp (S.ep ye)).2 (S.ea xe) (S.ea ye) ne
      (F.restAnchor zk) (Finset.mem_filter.mp (Finset.mem_sdiff.mp zk).1).2 zx zy

theorem unMin : m ≤ S.unexposed.card + F.rest.card + 5 := by
  have eq := S.unexposedCount
  have le : S.E.card ≤ (S.E \ (F.left.R ∪ F.right.R)).card + (F.left.R ∪ F.right.R).card :=
    Finset.card_le_card_sdiff_add_card
  rw [Finset.card_union_of_disjoint F.dis,F.left.rSize,F.right.rSize] at le
  have bound := F.uncovered
  omega

theorem rSparse : edgeCount G F.R + 1 ≤ F.R.card := by
  let P : Nodes n := {p,q}
  let D := (P \ S.L) ∪ (S.E \ (F.left.R ∪ F.right.R))
  have lp : S.L ⊆ P := Finset.filter_subset _ _
  have size := Finset.card_sdiff_add_card_eq_card lp
  rw [show P.card = 2 by simp [P,S.ne]] at size
  have cap : D.card ≤ 2 := by
    have le := Finset.card_union_le (P \ S.L) (S.E \ (F.left.R ∪ F.right.R))
    have pay := F.uncovered.trans ((Finset.card_le_card F.restAnchor).trans S.x_le_l)
    unfold D
    omega
  have m6 := S.width
  have one := F.lOne
  have r := F.rSize
  apply sparsePool G _ B D (S.cut.apart.mono F.subsetA (Finset.Subset.refl _))
    (by omega) cap
  intro x hx xd
  obtain ⟨h,xr⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨xa,xl⟩ := Finset.mem_sdiff.mp h
  exact S.a_thin x xa
    (fun xp => xd (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨xp,xl⟩))))
    (fun xe => xd (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨xe,xr⟩))))

end BlueDuo
#print axioms BlueDuo.rSize
#print axioms BlueDuo.unMin
#print axioms BlueDuo.rSparse
end Formal384b.Anchored
