module

public import HAnchorBlueBlockDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}

namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem lightInternal (x : Fin n) (xl : x ∈ S.L) (z : Fin n) (zb : z ∈ B)
    (xz : G.adj x z = true) :
    G.trianglesAt x ≤ edgeCount G (nbr G A x) + (nbr G A x).card + 1 := by
  have xp : x ∈ ({p,q} : Nodes n) := (Finset.mem_filter.mp xl).1
  have pin : x ∈ contacts G t := by rw [S.pair]; exact xp
  have tx := (S.tipEdge x).mpr xp
  have thin : Thin G (actualHigh G) x := by
    intro a b xa' xb' ao bo
    exact (uniqueLow S.C S.two pin a xa' ao).trans (uniqueLow S.C S.two pin b xb' bo).symm
  let N := nbr G (actualHigh G) x
  have tip : degreeOn G N t ≤ 1 := by
    have out : x ∉ nbr G N t := by simp [N,nbr,G.loopless]
    have le := degreeLower G t (insert x (nbr G N t)) (by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst y; exact tx
      · exact (Finset.mem_filter.mp h).2)
    rw [Finset.card_insert_of_notMem out,S.two] at le
    change (nbr G N t).card ≤ 1
    omega
  have through : degreeOn G (nbr G A x) z ≤ (nbr G A x).card := Finset.card_filter_le _ _
  have bz := S.lightOnly x xl z zb xz
  have eq : N = insert z (nbr G A x) := by
    unfold N
    rw [← S.cut.cover,Finset.union_comm]
    change (B ∪ A).filter _ = _
    rw [Finset.filter_union]
    change nbr G B x ∪ nbr G A x = _
    rw [bz,Finset.singleton_union]
  have zn : z ∉ nbr G A x := fun h => S.cut.toRule.swap.out zb (Finset.mem_filter.mp h).1
  have rank : G.trianglesAt x = edgeCount G N + degreeOn G N t :=
    thin.split S.tOut ((G.symm _ _).trans tx)
  have edges : edgeCount G N = edgeCount G (nbr G A x) + degreeOn G (nbr G A x) z := by
    rw [eq,edgeInsert G _ _ zn]
  omega

end Solo

variable {S : Solo m G t p q A B}
namespace Blue
variable (F : Blue S f g)
include F

theorem lightEight (x : Fin n) (xl : x ∈ S.L) : G.trianglesAt x ≤ 8 := by
  have xp : x ∈ ({p,q} : Nodes n) := (Finset.mem_filter.mp xl).1
  obtain ⟨z,zb,xz⟩ := S.cut.red x xp
  have zx := S.light xl zb xz
  have cost := S.lightCost x xl z zb xz
  have pay := S.rootPool x xp
  by_cases zt : z ∈ S.T
  · have d : degreeOn G A z = 2 := (Finset.mem_filter.mp zt).2
    have e := F.eThree
    have cap := Nat.mul_le_mul (show S.E.card+1 ≤ 4 by omega) e
    omega
  have zoff : z ∉ F.K := fun h => zt (F.kt h)
  have empty := Finset.card_le_card (Finset.insert_subset zx F.kx)
  rw [Finset.card_insert_of_notMem zoff] at empty
  have width := S.anchorBound
  have bound := F.exposed
  have cap := Nat.mul_le_mul (show S.E.card+1 ≤ 3 by omega) (show S.E.card ≤ 2 by omega)
  by_cases big : 3 < degreeOn G A z
  · let N := nbr G A x
    let D := (({p,q} : Nodes n).erase x) ∪ S.E
    have le := F.oneLeaf x xl z (S.lightOnly x xl z zb xz) big
    have few : D.card ≤ 3 := by
      have dl := Finset.card_union_le (({p,q} : Nodes n).erase x) S.E
      rw [Finset.card_erase_of_mem xp,show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at dl
      unfold D
      omega
    have sub : N ⊆ (N ∩ S.unexposed) ∪ D := by
      intro y hy
      obtain ⟨ya,xy⟩ := Finset.mem_filter.mp hy
      by_cases yp : y ∈ ({p,q} : Nodes n)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inl (Finset.mem_erase.mpr ⟨(edgeNe G xy).symm,yp⟩))))
      by_cases ye : y ∈ S.E
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ye)))
      have yu : y ∈ S.unexposed := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ya,yp⟩,ye⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hy,yu⟩))
    have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have rank := S.lightInternal x xl z zb xz
    unfold N at c
    omega
  · omega

end Blue
#print axioms Solo.lightInternal
#print axioms Blue.lightEight
end Formal384b.Anchored
