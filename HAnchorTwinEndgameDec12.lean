module

public import HAnchorTwinOrdinaryDec12
public import HAnchorTwinExactDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BlueDuo
variable (F : BlueDuo S a c u v)

include F

theorem unexposedSub : S.unexposed ⊆ F.R := by
  intro x h
  obtain ⟨xp,xe⟩ := Finset.mem_sdiff.mp h
  obtain ⟨xa,xr⟩ := Finset.mem_sdiff.mp xp
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨xa,fun xl => xr (Finset.mem_filter.mp xl).1⟩,?_⟩
  intro mem
  apply xe
  rcases Finset.mem_union.mp mem with l|r
  · exact Finset.mem_filter.mpr ⟨xp,a,F.left.ft,(Finset.mem_filter.mp l).2⟩
  exact Finset.mem_filter.mpr ⟨xp,c,F.right.ft,(Finset.mem_filter.mp r).2⟩

theorem noFullR (six : m = 6) (one : S.X.card = 1) (empty : F.rest.card = 0)
    {y} (yq : y ∈ F.right.R) (size : (nbr G A y).card = 2)
    (all : ∀ i ∈ nbr G A y, ∀ j ∈ nbr G A y, i ≠ j → G.adj i j = true)
    (sub : nbr G A y ⊆ F.R) : False := by
  have l := S.x_le_l
  have limit := F.lOne
  have count := F.rSize
  have eq : nbr G A y = F.R := Finset.eq_of_subset_of_card_le sub (by omega)
  have pos := F.unMin
  obtain ⟨x,xu⟩ := Finset.card_pos.mp (show 0 < S.unexposed.card by omega)
  have xn : x ∈ nbr G A y := by rw [eq]; exact F.unexposedSub xu
  have notY : y ∉ nbr G A y := by simp [nbr,G.loopless]
  have extra : 0 < ((nbr G A y).erase x).card := by rw [Finset.card_erase_of_mem xn,size]; decide
  obtain ⟨z,hz⟩ := Finset.card_pos.mp extra
  obtain ⟨zx,zn⟩ := Finset.mem_erase.mp hz
  obtain ⟨xp,xe⟩ := Finset.mem_sdiff.mp xu
  have thin := S.a_thin x (S.unexposedA xu) (Finset.mem_sdiff.mp xp).2 xe
  have xy := (G.symm _ _).trans (Finset.mem_filter.mp xn).2
  have zy := thin z y (all x xn z zn zx.symm) xy
    (S.cut.toRule.out (Finset.mem_filter.mp zn).1) (S.cut.toRule.out (F.right.ra yq))
  exact notY (zy ▸ zn)

theorem noTouchP {b} (bb : b ∈ B) (bx : b ∉ S.X) (ba : b ≠ a)
    (bu : b ≠ u) (pos : 1 ≤ degreeOn G B b)
    {x} (xp : x ∈ F.left.R) (bx' : G.adj b x = true) : False :=
  F.noIntruder (w:=b) ⟨Finset.mem_erase.mpr ⟨bu,Finset.mem_sdiff.mpr ⟨bb,bx⟩⟩,
    ba,pos,x,xp,(G.symm _ _).trans bx'⟩

theorem incidentFree {y} (wv : w ∈ F.right.V) (wc : w ≠ c) (yq : y ∈ F.right.R)
    (yw : G.adj y w = true) (vw : G.adj v w = true) :
    v ∈ S.X ∧ w ≠ a ∧ w ≠ u := by
  have vx : v ∈ S.X := by
    by_contra outside
    have eq := S.quiet F.left.zero v F.right.gb outside w c vw ((G.symm _ _).trans F.right.fg)
      (S.cut.toRule.swap.out (F.right.vb wv)) (S.cut.toRule.swap.out F.right.fb)
    exact wc eq
  have wa : w ≠ a := by
    intro e
    subst w
    exact Finset.disjoint_left.mp F.dis
      (Finset.mem_filter.mpr ⟨F.right.ra yq,(G.symm _ _).trans yw⟩) yq
  have wu : w ≠ u := by
    intro e
    subst w
    have eq := S.quiet F.left.zero u F.left.gb (F.right.vx wv)
      a v ((G.symm _ _).trans F.left.fg) ((G.symm _ _).trans vw)
      (S.cut.toRule.swap.out F.left.fb) (S.cut.toRule.swap.out F.right.gb)
    exact F.av eq
  exact ⟨vx,wa,wu⟩

theorem spareEmpty (vx : v ∈ S.X)
    (links : ∀ i ∈ F.right.R, i ∉ ({p,q} : Nodes n) ∧ G.adj i v = true) :
    F.rest.card = 0 := by
  by_contra nonzero
  obtain ⟨i,ir⟩ := Finset.card_pos.mp (show 0 < F.rest.card by omega)
  have iv := Finset.card_le_one.mp F.anchorCap i (F.restAnchor ir) v vx
  subst i
  obtain ⟨x,xq⟩ := Finset.card_pos.mp (show 0 < F.right.R.card by rw [F.right.rSize];decide)
  obtain ⟨z,zq,zx⟩ := F.right.other x xq
  exact S.anchorMiss z x v (links z zq).1 (links x xq).1 (F.right.ra zq) (F.right.ra xq) zx vx
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ir).1).2
    ((G.symm _ _).trans (links z zq).2) ((G.symm _ _).trans (links x xq).2)

#print axioms noFullR
#print axioms incidentFree
#print axioms spareEmpty

end BlueDuo
end Formal384b.Anchored
