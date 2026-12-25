module

public import HAnchorMixedRootsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Mixed.Frame
variable {x u y z : Fin n} (D : Frame m G t p q x u y z A B)
include D

theorem lightX (r : Fin n) (rl : r ∈ D.toSolo.L) :
    bit G r x ≤ (D.K ∩ D.toSolo.X).card := by
  by_cases rx : G.adj r x = true
  · rw [bitBy G r x rx]
    obtain ⟨b,rb,xb⟩ := D.C.paid r x rx
    have hi := D.toSolo.highOnly (D.toSolo.aHigh D.xA) D.xOut b xb
    rw [← D.cut.cover] at hi
    have bb : b ∈ B := (Finset.mem_union.mp hi).resolve_left (by
      intro ba
      have one : (nbr G A x).card ≤ 1 := D.xOne.le
      exact edgeNe G rb (Finset.card_le_one.mp one
        r (Finset.mem_filter.mpr ⟨D.toSolo.la rl,(G.symm _ _).trans rx⟩)
        b (Finset.mem_filter.mpr ⟨ba,xb⟩)))
    exact Finset.card_pos.mpr ⟨b,Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨bb,xb⟩,D.toSolo.light rl bb rb⟩⟩
  · rw [bitOff G r x rx]; omega

theorem noLeafSix (six : m = 6) (r : Fin n) (rl : r ∈ D.toSolo.L) :
    ((((nbr G A r) ∩ D.U).erase x) \ D.IA).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a h
  obtain ⟨e,off⟩ := Finset.mem_sdiff.mp h
  obtain ⟨ax,hit⟩ := Finset.mem_erase.mp e
  obtain ⟨an',au⟩ := Finset.mem_inter.mp hit
  obtain ⟨aa,ra⟩ := Finset.mem_filter.mp an'
  let N := B \ insert y D.K
  have sub : N ⊆ B := Finset.sdiff_subset
  have size : N.card = 3 := by
    have out : y ∉ D.K := fun h => D.miss (Finset.mem_filter.mp h).2
    unfold N
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset D.yB D.kB),
      Finset.card_insert_of_notMem out,D.kSize,D.toSolo.bSize,six]
  have small := sparsePool G N A D.toSolo.X (D.cut.apart.symm.mono_left sub)
    (by omega) (D.toSolo.anchorBound.trans (by decide)) (by
      intro b bn bx
      exact D.vThin (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨sub bn,bx⟩,
        fun bk => (Finset.mem_sdiff.mp bn).2 (Finset.mem_insert.mpr (Or.inr bk))⟩))
  have inc : nbr G B a ⊆ N := by
    intro b hb
    obtain ⟨bb,ab⟩ := Finset.mem_filter.mp hb
    have ba : G.adj b a = true := (G.symm _ _).trans ab
    apply Finset.mem_sdiff.mpr
    refine ⟨bb,?_⟩
    intro h'
    rcases Finset.mem_insert.mp h' with eq | bk
    · subst b; exact D.unexposed au D.yT ba
    exact D.lightLeafMiss rl au ax off ra b bk ba
  have cap := edgeMono G inc
  have cost : degreeOn G (nbr G B a) r ≤ degreeOn G B r := by
    apply Finset.card_le_card
    intro b bh
    obtain ⟨bn,rb⟩ := Finset.mem_filter.mp bh
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp bn).1,rb⟩
  have one : degreeOn G B r = 1 := (Finset.mem_filter.mp rl).2
  have eq := (D.uThin au).split (D.cut.toRule.out (D.toSolo.la rl)) ((G.symm _ _).trans ra)
  have high := D.toSolo.heavy a (D.toSolo.aHigh aa)
    (by rw [D.fa,Finset.mem_singleton]; exact ax)
    (fun h => D.cut.toRule.out aa (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
  omega

theorem looseCostSix (six : m = 6) (r : Fin n) (rl : r ∈ D.toSolo.L)
    (notT : (D.toSolo.T ∩ D.toSolo.X).card = 0) :
    G.trianglesAt r ≤ D.M := by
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
  have u1 : U.card = 0 := D.noLeafSix six r rl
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
  have paid := D.lightX r rl
  unfold M
  omega

end Mixed.Frame
#print axioms Mixed.Frame.lightX
#print axioms Mixed.Frame.noLeafSix
#print axioms Mixed.Frame.looseCostSix
end Formal384b.Anchored
