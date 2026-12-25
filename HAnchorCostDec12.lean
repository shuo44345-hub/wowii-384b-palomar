module

public import HAnchorCountsDec12
public import HAnyEarChargeDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

/-- External cost of a light root, even if B has a free fragile
point. The two separate +1 terms for the tip and for the root in
the anchor's A neighborhood cancel. -/
theorem lightCost (x : Fin n) (xl : x ∈ S.L) (z : Fin n) (zb : z ∈ B)
    (xz : G.adj x z = true) :
    G.trianglesAt x ≤ edgeCount G (nbr G A x) + degreeOn G A z := by
  have xa := S.la xl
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
  have zx : G.adj z x = true := (G.symm _ _).trans xz
  have through : degreeOn G (nbr G A x) z + 1 ≤ degreeOn G A z := by
    have sub : insert x (nbr G (nbr G A x) z) ⊆ nbr G A z := by
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst y; exact Finset.mem_filter.mpr ⟨xa,zx⟩
      obtain ⟨yn,zy⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp yn).1,zy⟩
    have le := Finset.card_le_card sub
    rwa [Finset.card_insert_of_notMem (show x ∉ nbr G (nbr G A x) z by simp [nbr,G.loopless])] at le
  have one : (nbr G B x).card = 1 := (Finset.mem_filter.mp xl).2
  have bz : nbr G B x = {z} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨zb,xz⟩))
      (show (nbr G B x).card ≤ ({z} : Nodes n).card by rw [one,Finset.card_singleton])).symm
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

/-- An A-internal triangle using a root can use only the other
root and exposed nonroots. -/
theorem rootPool (x : Fin n) (xp : x ∈ ({p,q} : Nodes n)) :
    2 * edgeCount G (nbr G A x) ≤ (S.E.card + 1) * S.E.card := by
  let C := (({p,q} : Nodes n).erase x) ∪ S.E
  have ca : C.card ≤ S.E.card + 1 := by
    have le := Finset.card_union_le (({p,q} : Nodes n).erase x) S.E
    rw [Finset.card_erase_of_mem xp,show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at le
    unfold C
    omega
  have pool := FreeEar.count_active G (nbr G A x) C (by
    intro v vn w wn vw
    obtain ⟨va,xv⟩ := Finset.mem_filter.mp vn
    obtain ⟨wa,xw⟩ := Finset.mem_filter.mp wn
    apply Finset.mem_union.mpr
    by_cases vp : v ∈ ({p,q} : Nodes n)
    · exact Or.inl (Finset.mem_erase.mpr ⟨(edgeNe G xv).symm,vp⟩)
    right
    by_contra ve
    have eq := S.a_thin v va vp ve x w ((G.symm _ _).trans xv) vw
      (S.cut.toRule.out (S.cut.left xp)) (S.cut.toRule.out wa)
    exact edgeNe G xw eq)
  have eb := edgeBound G C
  have le := Nat.mul_le_mul ca (show C.card - 1 ≤ S.E.card by omega)
  omega

end Solo
#print axioms Solo.lightCost
#print axioms Solo.rootPool
end Formal384b.Anchored
