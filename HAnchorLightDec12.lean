module

public import HAnchorCostDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem tightRank (stable : S.T ⊆ S.X) (x : Fin n) (xl : x ∈ S.L)
    (z : Fin n) (zt : z ∈ S.T) (xz : G.adj x z = true) :
    G.trianglesAt x ≤ 5 := by
  have le := S.lightCost x xl z (S.tb zt) xz
  rw [show degreeOn G A z = 2 from (Finset.mem_filter.mp zt).2] at le
  have ep := S.rootPool x (Finset.mem_filter.mp xl).1
  have two := (S.e_le_t stable).trans ((Finset.card_le_card stable).trans
    (S.x_le_l.trans S.lSize))
  have prod := Nat.mul_le_mul (show S.E.card + 1 ≤ 3 by omega) two
  omega

theorem disjointAnchor (z : Fin n) (zb : z ∈ B) (loose : z ∉ S.T) (pin : S.T ⊆ S.X)
    (pos : 0 < S.T.card) : degreeOn G A z ≤ m := by
  obtain ⟨w,wt⟩ := Finset.card_pos.mp pos
  obtain ⟨x,xl,eq⟩ := S.witness (pin wt)
  by_contra many
  have e := allNeighbors G A z (by rw [S.aSize]; omega) x (S.la xl)
  have hit : z ∈ nbr G B x := Finset.mem_filter.mpr ⟨zb,(G.symm _ _).trans e⟩
  rw [eq,Finset.mem_singleton] at hit
  subst z
  exact loose wt

theorem lightRank (stable : S.T ⊆ S.X) (x : Fin n) (xl : x ∈ S.L) :
    G.trianglesAt x ≤ m+1 := by
  have wide := S.width
  have xp : x ∈ ({p,q} : Nodes n) := (Finset.mem_filter.mp xl).1
  obtain ⟨z,zb,xz⟩ := S.cut.red x xp
  by_cases zt : z ∈ S.T
  · have le := S.tightRank stable x xl z zt xz
    omega
  have ep := S.rootPool x xp
  have le := S.lightCost x xl z zb xz
  have et := S.e_le_t stable
  by_cases empty : S.T.card = 0
  · rw [show S.E.card = 0 by omega] at ep
    have cap : degreeOn G A z ≤ A.card := Finset.card_filter_le _ _
    rw [S.aSize] at cap
    omega
  have cap := S.disjointAnchor z zb zt stable (by omega)
  have sub := Finset.insert_subset (S.light xl zb xz) stable
  have bound := (Finset.card_le_card sub).trans (S.x_le_l.trans S.lSize)
  rw [Finset.card_insert_of_notMem zt] at bound
  have prod := Nat.mul_le_mul (show S.E.card+1 ≤ 2 by omega) (show S.E.card ≤ 1 by omega)
  omega

end Solo
#print axioms Solo.tightRank
#print axioms Solo.disjointAnchor
#print axioms Solo.lightRank
end Formal384b.Anchored
