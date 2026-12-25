module

public import HAnchorMixedMateBaseDec12

@[expose] public section

/-! With y and z paired, an A intruder would force both opposite
    centers of x to have rank four. -/

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem mateOppSub (zv : z ∈ D.V) {a r} (ai : a ∈ D.IA) (rk : r ∈ D.K) :
    nbr G B r ⊆ D.Y6 := by
  intro b h
  obtain ⟨bb,rb⟩ := Finset.mem_filter.mp h
  have br := (G.symm b r).trans rb
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨bb,?_⟩,
    fun bk => (D.iaProfile ai).apart r rk b bk rb⟩
  rw [Finset.mem_insert,Finset.mem_singleton]
  rintro (eq|eq)
  · subst b
    have e := D.mateYOnly (D.kB rk) br
    exact (Finset.mem_sdiff.mp zv).2 (e ▸ rk)
  · subst b
    have e := D.mateZOnly zv (D.kB rk) br
    exact (Finset.mem_sdiff.mp D.yV).2 (e ▸ rk)

theorem mateOppCost (zv : z ∈ D.V) (all : D.toSolo.X ⊆ D.toSolo.T)
    {a r} (ai : a ∈ D.IA) (rk : r ∈ D.K) (one : (nbr G B r).card ≤ 1) :
    G.trianglesAt r ≤ 4 ∧ ¬ nbr G B r ⊆ D.toSolo.X := by
  have pro := D.iaProfile ai
  let N := nbr G A r
  have rb := D.kB rk
  have ry : r ≠ y := fun e => (Finset.mem_sdiff.mp D.yV).2 (e ▸ rk)
  have high := D.mateFourB rb ry
  have xn : x ∈ N := by unfold N; rw [pro.rows r rk]; simp
  have size : N.card = 3 := pro.low r rk
  have low : edgeCount G N ≤ 2 := by
    have cost := edgeBound G (N.erase x)
    rw [Finset.card_erase_of_mem xn,size] at cost
    have cap : degreeOn G N x ≤ 1 :=
      (degreeMono G (show N ⊆ A from Finset.filter_subset _ _) x).trans D.xOne.le
    rw [edgeErase G xn]
    omega
  have someB : (nbr G B r).Nonempty := by
    by_contra empty
    have sub : nbr G Finset.univ r ⊆ N := by
      intro i hi
      have ri := (Finset.mem_filter.mp hi).2
      have h := D.toSolo.highOnly (D.toSolo.bHigh rb) (D.toSolo.bOff rb) i ri
      rw [← D.cut.cover] at h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp h).resolve_right
        (fun ib => empty ⟨i,Finset.mem_filter.mpr ⟨ib,ri⟩⟩),ri⟩
    rw [trueRank] at high
    have e := edgeMono G sub
    omega
  obtain ⟨b,hb⟩ := someB
  have by6 := D.mateOppSub zv ai rk hb
  have bo := (Finset.mem_sdiff.mp by6).2
  obtain ⟨bb,edge⟩ := Finset.mem_filter.mp hb
  have off : G.adj b x ≠ true := fun bx =>
    bo (Finset.mem_filter.mpr ⟨bb,(G.symm _ _).trans bx⟩)
  have thin : Thin G A r := (thinOff _ _ _).mpr (by
    have tot := D.toSolo.total (D.toSolo.bHigh rb) (D.toSolo.bOff rb)
    have cost := degreeOff G A r
    change degreeOn G B r ≤ 1 at one
    omega)
  have eq : G.trianglesAt r = edgeCount G N + degreeOn G N b :=
    thin.split (D.cut.toRule.swap.out bb) edge
  have sub : nbr G N b ⊆ N.erase x := by
    intro i hi
    obtain ⟨h,bi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun e => off (e ▸ bi),h⟩
  have cmp := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem xn,size] at cmp
  change degreeOn G N b ≤ 3-1 at cmp
  refine ⟨by omega,?_⟩
  intro only
  have miss := D.unexposed (Finset.mem_filter.mp ai).1 (all (only hb))
  have lim : nbr G N b ⊆ ({u} : Nodes n) := by
    intro i hi
    obtain ⟨h,bi⟩ := Finset.mem_filter.mp hi
    unfold N at h
    rw [pro.rows r rk,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h
    exact Finset.mem_singleton.mpr ((h.resolve_left (fun e => off (e ▸ bi))).resolve_right
      (fun e => miss (e ▸ bi)))
  have cap : degreeOn G N b ≤ 1 := (Finset.card_le_card lim).trans (Finset.card_singleton u).le
  omega

theorem mateNoIA (small : m = 6) (zv : z ∈ D.V) (all : D.toSolo.X ⊆ D.toSolo.T)
    {a} (ai : a ∈ D.IA) : False := by
  have has (r) (rk : r ∈ D.K) : ¬ nbr G B r ⊆ D.toSolo.X := by
    intro h
    have one := (Finset.card_le_card h).trans D.toSolo.anchorBound
    exact (D.mateOppCost zv all ai rk one).2 h
  have rank (r s) (rk : r ∈ D.K) (sk : s ∈ D.K) (ne : r ≠ s) :
      G.trianglesAt r = 4 := by
    obtain ⟨b,bs,bx⟩ := Finset.not_subset.mp (has s sk)
    have by6 := D.mateOppSub zv ai sk bs
    have br : b ∉ nbr G B r := by
      intro hr
      exact ne (D.vThin (D.mateYV by6 bx) r s
        ((G.symm _ _).trans (Finset.mem_filter.mp hr).2)
        ((G.symm _ _).trans (Finset.mem_filter.mp bs).2)
        (D.cut.toRule.swap.out (D.kB rk)) (D.cut.toRule.swap.out (D.kB sk)))
    have cmp := Finset.card_le_card (Finset.insert_subset by6 (D.mateOppSub zv ai rk))
    rw [Finset.card_insert_of_notMem br,D.mateYSize small zv] at cmp
    have hi := D.mateFourB (D.kB rk) (fun e => (Finset.mem_sdiff.mp D.yV).2 (e ▸ rk))
    exact le_antisymm (D.mateOppCost zv all ai rk (by omega)).1 hi
  obtain ⟨r,s,ne,h⟩ := Finset.card_eq_two.mp D.kSize
  have rk : r ∈ D.K := by rw [h]; simp
  have sk : s ∈ D.K := by rw [h]; simp
  exact ne (D.C.unique (D.toSolo.bHigh (D.kB rk)) (D.toSolo.bHigh (D.kB sk))
    ((rank r s rk sk ne).trans (rank s r sk rk ne.symm).symm))

#print axioms mateOppCost
#print axioms mateNoIA

end Frame
end Formal384b.Anchored.Mixed
