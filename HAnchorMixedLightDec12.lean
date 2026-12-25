module

public import HAnchorMixedLeavesDec12
public import HAnchorMixedPoolDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Mixed.Frame
variable {x u y z : Fin n} (D : Frame m G t p q x u y z A B)
include D

theorem looseCost (r : Fin n) (rl : r ∈ D.toSolo.L)
    (notT : (D.toSolo.T ∩ D.toSolo.X).card = 0) :
    G.trianglesAt r ≤ 8 + D.IA.card + bit G r x := by
  have xp : r ∈ ({p,q} : Nodes n) := (Finset.mem_filter.mp rl).1
  obtain ⟨b,bb,rb⟩ := D.cut.red r xp
  have le := D.toSolo.lightInternal r rl b bb rb
  have cost := D.toSolo.rootPool r xp
  have es := D.eSize
  rw [notT] at es
  have prod := Nat.mul_le_mul (show D.toSolo.E.card+1 ≤ 3 by omega)
    (show D.toSolo.E.card ≤ 2 by omega)
  let N := nbr G A r
  let C := (({p,q} : Nodes n).erase r) ∪ D.toSolo.E
  have small : C.card ≤ 3 := by
    have cc := Finset.card_union_le (({p,q} : Nodes n).erase r) D.toSolo.E
    rw [Finset.card_erase_of_mem xp,show ({p,q} : Nodes n).card = 2 by simp [D.ne]] at cc
    unfold C
    omega
  let U := ((N ∩ D.U).erase x) \ D.IA
  have u1 : U.card ≤ 1 := D.lightLeaves r rl
  have sub : N.erase x ⊆ C ∪ U ∪ D.IA := by
    intro w h
    obtain ⟨wx,wn⟩ := Finset.mem_erase.mp h
    by_cases sa : w ∈ D.IA
    · exact Finset.mem_union.mpr (Or.inr sa)
    apply Finset.mem_union.mpr
    left
    obtain ⟨wa,rw'⟩ := Finset.mem_filter.mp wn
    by_cases wp : w ∈ ({p,q} : Nodes n)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_erase.mpr ⟨(edgeNe G rw').symm,wp⟩))))
    by_cases we : w ∈ D.toSolo.E
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr we)))
    have wu : w ∈ D.U := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨wa,wp⟩,we⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨wx,Finset.mem_inter.mpr ⟨wn,wu⟩⟩,sa⟩))
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have cu := Finset.card_union_le C U
  have cut : N.card ≤ (N.erase x).card + bit G r x := by
    by_cases h : x ∈ N
    · rw [Finset.card_erase_of_mem h,bitBy G _ _ (Finset.mem_filter.mp h).2]
      omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  change G.trianglesAt r ≤ edgeCount G N + N.card + 1 at le
  change 2 * edgeCount G N ≤ _ at cost
  omega

theorem lightRefined (r : Fin n) (rl : r ∈ D.toSolo.L)
    (notT : (D.toSolo.T ∩ D.toSolo.X).card = 0) (miss : G.adj r x ≠ true) :
    G.trianglesAt r ≤ 8 + D.IA.card := by
  have le := D.looseCost r rl notT
  rwa [bitOff G r x miss,Nat.add_zero] at le

theorem lightRank (big : 7 ≤ m) {a} (al : a ∈ D.toSolo.L) : G.trianglesAt a ≤ D.M := by
  by_cases none : (D.toSolo.T ∩ D.toSolo.X).card = 0
  · have le := D.looseCost a al none
    have b := bitLe G a x
    unfold M
    omega
  obtain ⟨b,bt⟩ := Finset.card_pos.mp
    (show 0 < (D.toSolo.T ∩ D.toSolo.X).card by omega)
  obtain ⟨tb,bx⟩ := Finset.mem_inter.mp bt
  have bb := D.toSolo.tb tb
  obtain ⟨c,cb,ac⟩ := D.cut.red a (Finset.mem_filter.mp al).1
  have cx := D.toSolo.light al cb ac
  have eq := Finset.card_le_one.mp D.toSolo.anchorBound c cx b bx
  subst c
  have cost := D.toSolo.lightCost a al b bb ac
  rw [show degreeOn G A b = 2 from (Finset.mem_filter.mp tb).2] at cost
  have internal := D.toSolo.rootPool a (Finset.mem_filter.mp al).1
  have small := D.eSize
  have one : (D.toSolo.T ∩ D.toSolo.X).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans D.toSolo.anchorBound
  have prod := Nat.mul_le_mul (show D.toSolo.E.card + 1 ≤ 4 by omega)
    (show D.toSolo.E.card ≤ 3 by omega)
  unfold M
  omega

end Mixed.Frame
#print axioms Mixed.Frame.looseCost
#print axioms Mixed.Frame.lightRefined
#print axioms Mixed.Frame.lightRank
end Formal384b.Anchored
