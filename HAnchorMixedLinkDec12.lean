module

public import HAnchorMixedPairDec12
public import HAnchorLeavesDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem npSub {c} (cv : c ∈ D.V) : nbr G A c ⊆ D.P := by
  intro a h
  exact D.seesP cv (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2

theorem representatives {c} (cv : c ∈ D.V) :
    ∃ L : Nodes n, (∀ a ∈ L, D.Regular a) ∧ (∀ a ∈ L, G.adj c a = true) ∧
      (∀ a ∈ L, ∀ b ∈ L, G.adj a b ≠ true) ∧
      edgeCount G (nbr G A c) ≤ 6 + D.IA.card + L.card := by
  let N := nbr G A c
  have np : N ⊆ D.P := D.npSub cv
  have cost := edgeBound G D.H
  have prod := Nat.mul_le_mul D.four (show D.H.card - 1 ≤ 3 by have le := D.four; omega)
  have six : edgeCount G D.H ≤ 6 := by omega
  obtain ⟨F,fn,non,act,free,charge⟩ := leaves G N D.H (D.nThin np)
  refine ⟨F \ D.IA,?_,?_,?_,?_⟩
  · intro a h
    obtain ⟨af,off⟩ := Finset.mem_sdiff.mp h
    have ap := np (fn af)
    have au := D.noCenter ap (non a af)
    have ax : a ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp ap).1).1
    have pos := act a af
    have pay := pos.trans (degreeMono G (np.trans D.pA) a)
    refine ⟨au,off,ax,?_,pay⟩
    intro eq
    subst a
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (nbr G N u).card from pos)
    obtain ⟨inn,ui⟩ := Finset.mem_filter.mp hi
    have ia := D.pA (np inn)
    have ix := (Finset.mem_erase.mp (Finset.mem_sdiff.mp (np inn)).1).1
    exact ix (D.uThin au _ _ ui ((G.symm _ _).trans D.xu)
      (D.cut.toRule.out ia) (D.cut.toRule.out D.xA))
  · exact fun a h => (Finset.mem_filter.mp (fn (Finset.mem_sdiff.mp h).1)).2
  · exact fun a h b k => free a (Finset.mem_sdiff.mp h).1 b (Finset.mem_sdiff.mp k).1
  · have sz := Finset.card_sdiff_add_card_inter F D.IA
    have lim : (F ∩ D.IA).card ≤ D.IA.card := Finset.card_le_card Finset.inter_subset_right
    change edgeCount G N ≤ _
    omega

theorem linkSmall (all : D.toSolo.X ⊆ D.toSolo.T) {c} (cv : c ∈ D.V) :
    edgeCount G (nbr G A c) ≤ 9 + D.IA.card ∧
      (D.W.card < 4 → edgeCount G (nbr G A c) ≤ 7 + D.IA.card) := by
  obtain ⟨L,reg,seen,free,pay⟩ := D.representatives cv
  have cap := D.leafCap all (D.Vsub cv) reg seen free
  refine ⟨by omega,?_⟩
  intro lt
  have one : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have seats := D.pairCost all (reg a ha) (reg b hb) ne (free a ha b hb) (D.Vsub cv)
      (seen a ha) (seen b hb)
    omega
  omega

theorem isolatedCost {c} (cv : c ∈ D.V) (iso : ¬ 1 ≤ degreeOn G B c) :
    G.trianglesAt c ≤ D.M := by
  have m6 := D.width
  have low := D.isolateB cv iso
  unfold M
  by_cases big : 7 ≤ m
  · omega
  have eq : nbr G Finset.univ c ⊆ nbr G A c := by
    intro i h
    have ci := (Finset.mem_filter.mp h).2
    have hi := D.toSolo.highOnly (D.toSolo.bHigh (D.Vsub cv)) (D.toSolo.bOff (D.Vsub cv)) i ci
    rw [←D.cut.cover] at hi
    have ia : i ∈ A := (Finset.mem_union.mp hi).resolve_right fun ib =>
      iso (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨ib,ci⟩⟩)
    exact Finset.mem_filter.mpr ⟨ia,ci⟩
  have pay := edgeMono G eq
  rw [←trueRank] at pay
  by_cases all : D.toSolo.X ⊆ D.toSolo.T
  · have w := D.wSmall
    have e := (D.linkSmall all cv).2 (by omega)
    omega
  have e := (edgeMono G (D.npSub cv)).trans (D.looseBudget all)
  omega

theorem matePay (zv : z ∈ D.V) : G.trianglesAt z ≤ edgeCount G (nbr G A z) + 2 := by
  have la := D.cut.toRule.swap.out D.yB
  rw [(D.vThin zv).split la ((G.symm _ _).trans D.yz)]
  have p := degreeMono G (show nbr G A z ⊆ A from Finset.filter_subset _ _) y
  have r : degreeOn G A y = 2 := D.rSize
  omega

theorem mateBig (big : 7 ≤ m) (zv : z ∈ D.V) : G.trianglesAt z ≤ D.M := by
  have low := D.matePay zv
  unfold M
  by_cases all : D.toSolo.X ⊆ D.toSolo.T
  · obtain ⟨e,sm⟩ := D.linkSmall all zv
    have w := D.wStrict zv
    by_cases seven : m = 7
    · have h := sm (by omega)
      omega
    omega
  have h := (edgeMono G (D.npSub zv)).trans (D.looseBudget all)
  omega

theorem actualB {b} (bv : b ∈ D.V) (out : b ∉ D.IB) (bz : b ≠ z) :
    G.trianglesAt b ≤ D.M := by
  have m6 := D.width
  by_cases eq : b = y
  · subst b; have h := D.yLo; unfold M; omega
  by_cases act : 1 ≤ degreeOn G B b
  · have h := D.plainB bv out eq bz act; unfold M; omega
  exact D.isolatedCost bv act

#print axioms isolatedCost
#print axioms mateBig
#print axioms actualB
end Frame
end Formal384b.Anchored.Mixed
