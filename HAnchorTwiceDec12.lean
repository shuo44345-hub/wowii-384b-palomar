module

public import HAnchorPoolsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

/-- Each independent pair of unexposed leaves sharing a B neighbor
must have two distinct common degree-three blockers. -/
theorem blockTwice (a x y : Fin n) (aa : a ∈ A) (xa : x ∈ A) (yb : y ∈ B)
    (ap : a ∉ ({p,q} : Nodes n)) (xp : x ∉ ({p,q} : Nodes n))
    (ne : a ≠ x) (miss : G.adj a x ≠ true)
    (ha : 1 ≤ degreeOn G A a) (hx : 1 ≤ degreeOn G A x)
    (ya : G.adj y a = true) (yx : G.adj y x = true)
    (ae : a ∉ S.E) (xe : x ∉ S.E) :
    2 ≤ (B.filter (fun z => degreeOn G A z = 3 ∧
      G.adj z a = true ∧ G.adj z x = true)).card := by
  let Z := B.filter (fun z => degreeOn G A z = 3 ∧
    G.adj z a = true ∧ G.adj z x = true)
  have get (v : Fin n) (vb : v ∈ B) (va : G.adj v a = true) (vx : G.adj v x = true) :
      ∃ z ∈ Z, z ≠ v := by
    obtain ⟨z,zb,ne',h⟩ := S.exchangeRaw a x v aa xa vb ap xp ne miss ha hx va vx
    rcases h with ⟨lo,e,_⟩ | ⟨d,za,zx,_⟩
    · have zt : z ∈ S.T := Finset.mem_filter.mpr ⟨zb,lo⟩
      rcases e with za | zx
      · exact False.elim (ae (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨aa,ap⟩,z,zt,za⟩))
      · exact False.elim (xe (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xa,xp⟩,z,zt,zx⟩))
    · exact ⟨z,Finset.mem_filter.mpr ⟨zb,d,za,zx⟩,ne'⟩
  obtain ⟨z,hz,_⟩ := get y yb ya yx
  obtain ⟨zb,_,za,zx⟩ := Finset.mem_filter.mp hz
  obtain ⟨w,hw,ne'⟩ := get z zb za zx
  exact Finset.one_lt_card.mpr ⟨w,hw,z,hz,ne'⟩

/-- Equality in the sparse-pool B estimate needs a loose anchor.
A second unpinned B vertex would have exactly the same rank. -/
theorem mateAnchor (zero : (flimsy G A B {p,q}).card = 0)
    (z : Fin n) (zb : z ∈ B) (zx : z ∉ S.X)
    (full : G.trianglesAt z = edgeCount G (A \ S.L) + (A \ S.L).card) :
    ∃ w ∈ S.X, w ∉ S.T := by
  let P := A \ S.L
  have sz : P.card + S.L.card = m+1 :=
    (Finset.card_sdiff_add_card_eq_card S.la).trans S.aSize
  have le := S.lSize
  have m6 := S.width
  have thin := S.b_pool z zb zx (S.quiet zero z zb zx)
  obtain ⟨w,h⟩ := thin.tight (show 0 < P.card by omega) full
  have wb : w ∈ B := by
    have hi := S.highOnly (S.bHigh zb) (S.bOff zb) w h.edge
    rw [← S.cut.cover] at hi
    rcases Finset.mem_union.mp hi with wa | wk
    · have wl : w ∈ S.L := by
        by_contra out
        exact h.out (Finset.mem_sdiff.mpr ⟨wa,out⟩)
      exact False.elim (zx (S.light wl zb ((G.symm _ _).trans h.edge)))
    · exact wk
  have wx : w ∈ S.X := by
    by_contra out
    have t' := S.b_pool w wb out (S.quiet zero w wb out)
    have zp : z ∉ P := fun h => S.cut.toRule.swap.out zb (Finset.mem_sdiff.mp h).1
    have tie := t'.twin zp h
    exact edgeNe G h.edge (S.C.unique (S.bHigh zb) (S.bHigh wb) (full.trans tie.symm))
  refine ⟨w,wx,?_⟩
  intro wt
  have sub : P ⊆ nbr G A w := fun y yp =>
    Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp yp).1,h.other _ yp⟩
  have small : (nbr G A w).card = 2 := (Finset.mem_filter.mp wt).2
  have bound := Finset.card_le_card sub
  omega

end Solo
#print axioms Solo.blockTwice
#print axioms Solo.mateAnchor
end Formal384b.Anchored
