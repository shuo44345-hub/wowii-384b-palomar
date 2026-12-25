module

public import HAnchorSingleBounds

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

include D

theorem yRank (only : D.X.card ≤ 1) (clear : a ∉ D.E)
    (y) (hy : y ∈ D.Y) : G.trianglesAt y ≤ 2*m-4 := by
  have width := D.width
  have ps := D.pSize
  have pb := D.pBudget
  have y0 := (D.yThin hy).bound
  have tl := D.tLe
  have xl := D.xLe
  have lc := D.lSize
  by_cases big : D.L.card = 2
  · omega
  by_cases zero : D.T.card = 0
  · have small := D.fewEdges zero (by omega) y hy
    omega
  have eq : D.T = D.X := Finset.eq_of_subset_of_card_le D.tx (by omega)
  by_contra high
  have flat : G.trianglesAt y = edgeCount G D.P + D.P.card := by omega
  obtain ⟨z,full⟩ := (D.yThin hy).tight (by omega) flat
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
  have notX : z ∉ D.X := by
    intro hz
    rw [← eq] at hz
    have two := (Finset.mem_filter.mp hz).2
    have seen : D.P ⊆ nbr G A z := fun i hi => Finset.mem_filter.mpr ⟨D.pa' hi,full.other i hi⟩
    have ne : D.P.card ≤ degreeOn G A z := Finset.card_le_card seen
    omega
  by_cases center : z ∈ D.Ctr
  · obtain ⟨V,vp,vw,_,many⟩ := D.cutLeaves D.P (Finset.Subset.refl _)
    have small := edgeBound G D.exceptions
    have k := D.exceptionCap
    have cap := Nat.mul_le_mul k (show D.exceptions.card-1 ≤ 1 by omega)
    have all : V ⊆ nbr G V z := fun i hi => Finset.mem_filter.mpr ⟨hi,full.other _ (vp hi)⟩
    have active : V.card ≤ degreeOn G V z := Finset.card_le_card all
    have sparse := D.sparseCtr clear center vw
    omega
  have zy := D.inY zb center notX
  have twin := (D.yThin zy).twin (fun h => D.cut.toRule.out (D.pa' h) (D.yb hy)) full
  have same : G.trianglesAt y = G.trianglesAt z := by omega
  exact edgeNe G full.edge (D.C.unique (D.toSolo.bHigh (D.yb hy)) (D.toSolo.bHigh zb) same)

#print axioms yRank

end Frame
end Formal384b.Anchored.SingleA
