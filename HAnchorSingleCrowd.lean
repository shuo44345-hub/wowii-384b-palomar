module

public import HAnchorSingleCharge
public import HAnchorSinglePools
public import HAnchorLeavesDec12
public import HAnchorCountsDec12

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

include D

theorem xLe : D.X.card ≤ D.L.card := D.toSolo.x_le_l
theorem eLe : D.E.card ≤ D.T.card := D.toSolo.e_le_t D.tx
theorem tLe : D.T.card ≤ D.X.card := Finset.card_le_card D.tx
theorem rootsCard : (({p,q} : Nodes n) \ D.L).card = 2-D.L.card := by
  have sub : D.L ⊆ ({p,q} : Nodes n) := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset sub,show ({p,q} : Nodes n).card = 2 by simp [D.ne]]

theorem cutLeaves (N : Nodes n) (np : N ⊆ D.P) :
    ∃ V ⊆ N, V ⊆ D.W ∧ (∀ i ∈ V, ∀ j ∈ V, G.adj i j ≠ true) ∧
      edgeCount G N ≤ edgeCount G D.exceptions + V.card := by
  have ns := np.trans D.pa'
  have thin (x) (xn : x ∈ N) (out : x ∉ D.exceptions) : degreeOn G N x ≤ 1 :=
    (D.pLeaf _ (np xn) out).internal (D.cut.apart.mono_left ns)
  obtain ⟨V,vn,avoid,positive,ind,bound⟩ := leaves G N D.exceptions thin
  refine ⟨V,vn,?_,ind,bound⟩
  intro x xv
  have xn := vn xv
  have xp := np xn
  have xa := ns xn
  have out := avoid x xv
  have se := Finset.mem_sdiff.mp xp
  have free : x ∉ ({p,q} : Nodes n) :=
    fun h => out (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,se.2⟩))
  have xe : x ∉ D.E := fun h => out (Finset.mem_union_right _ h)
  have d := positive x xv
  have one : degreeOn G A x = 1 :=
    le_antisymm ((D.pLeaf x xp out).internal D.cut.apart) (d.trans (degreeMono G ns x))
  have xu : x ≠ u := by
    intro e
    subst x
    obtain ⟨z,hz⟩ := Finset.card_pos.mp d
    obtain ⟨zn,uz⟩ := Finset.mem_filter.mp hz
    have unique : (nbr G A u).card ≤ 1 := one.le
    have eq := Finset.card_le_one.mp unique z (Finset.mem_filter.mpr ⟨ns zn,uz⟩)
      a (Finset.mem_filter.mpr ⟨D.aa,(G.symm _ _).trans D.ua.2⟩)
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (np zn)).1).1 eq
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨xa,free⟩,xe⟩,(Finset.mem_erase.mp se.1).1,xu,one⟩

/-- Without tight anchors, and with at most one light root,
    the A-side neighborhood of an ordinary B vertex spans ≤3 edges.
    Equality of the resulting rank bound is also excluded. -/
theorem fewEdges (none : D.T.card = 0) (low : D.L.card ≤ 1)
    (y) (hy : y ∈ D.Y) : G.trianglesAt y ≤ m+2 := by
  have et := D.eLe
  have clear : a ∉ D.E := fun h => by have he := Finset.card_pos.mpr ⟨_,h⟩; omega
  let N := nbr G D.P y
  have np : N ⊆ D.P := Finset.filter_subset _ _
  obtain ⟨V,vn,vw,ind,lim⟩ := D.cutLeaves N np
  have charge := D.leafCharge clear V vw ind y (D.yb hy)
    (fun i hi => (Finset.mem_filter.mp (vn hi)).2)
  have xc := D.xLe
  have ex := D.exCard
  have centers := edgeBound G D.exceptions
  have c1 : edgeCount G D.exceptions ≤ 1 := by
    have prod := Nat.mul_le_mul (show D.exceptions.card ≤ 2 by omega)
      (show D.exceptions.card-1 ≤ 1 by omega)
    omega
  have three : edgeCount G N ≤ 3 := by
    by_cases root : D.L.card = 0
    · have small : V.card ≤ 2 := by
        by_contra big
        have h := Nat.choose_le_choose 2 (show 3 ≤ V.card by omega)
        rw [show Nat.choose 3 2 = 3 by decide] at h
        omega
      omega
    have small : V.card ≤ 3 := by
      by_contra big
      have h := Nat.choose_le_choose 2 (show 4 ≤ V.card by omega)
      rw [show Nat.choose 4 2 = 6 by decide] at h
      omega
    rw [show D.exceptions.card - 1 = 0 by omega,Nat.mul_zero] at centers
    omega
  have upper := ((D.yThin hy).restrict (S:=N) (fun i hi yi =>
    Finset.mem_filter.mpr ⟨hi,yi⟩)).bound
  have cnt := Finset.card_le_card np
  have ps := D.pSize
  have width := D.width
  by_contra high
  have nEq : N = D.P := Finset.eq_of_subset_of_card_le np (by omega)
  have count : edgeCount G D.P = 3 := by rw [← nEq]; omega
  obtain ⟨z,full⟩ := (D.yThin hy).tight (by omega) (by omega)
  have zb : z ∈ B := by
    have all := D.toSolo.highOnly (D.toSolo.bHigh (D.yb hy)) (D.toSolo.bOff (D.yb hy)) _ full.edge
    have inside : z ∈ nbr G D.P y ∨ z ∈ B := by
      rw [← D.cut.cover] at all
      rcases Finset.mem_union.mp all with za|zb
      · have seen : z ≠ a := by
          intro e
          have cent : y ∈ D.Ctr := (D.centers y).mpr
            ⟨D.yb hy,(G.symm _ _).trans (e ▸ full.edge)⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 cent
        have noL : z ∉ D.L := fun h => (Finset.mem_sdiff.mp hy).2
          (D.light h (D.yb hy) ((G.symm _ _).trans full.edge))
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨seen,za⟩,noL⟩,full.edge⟩)
      exact Or.inr zb
    exact inside.resolve_left (fun h => full.out (Finset.mem_filter.mp h).1)
  by_cases center : z ∈ D.Ctr
  · have all : V ⊆ nbr G V z := fun i hi => Finset.mem_filter.mpr
      ⟨hi,full.other _ (np (vn hi))⟩
    have active : V.card ≤ degreeOn G V z := Finset.card_le_card all
    have sparse := D.sparseCtr clear center vw
    rw [nEq,count] at lim
    omega
  have notX : z ∉ D.X := fun hz => by have h := Finset.card_pos.mpr ⟨_,hz⟩; omega
  have zy : z ∈ D.Y := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨zb,center⟩,notX⟩
  have twin := (D.yThin zy).twin (fun h => D.cut.toRule.out (D.pa' h) (D.yb hy)) full
  have same : G.trianglesAt y = G.trianglesAt z := by omega
  exact edgeNe G full.edge (D.C.unique (D.toSolo.bHigh (D.yb hy)) (D.toSolo.bHigh zb) same)

#print axioms cutLeaves
#print axioms fewEdges

end Frame
end Formal384b.Anchored.SingleA
