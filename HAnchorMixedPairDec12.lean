module

public import HAnchorMixedBlockDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem wSmall : D.W.card + 3 ≤ m := by
  have count := Finset.card_sdiff_add_card_inter (B \ D.toSolo.X) D.K
  have num := Finset.card_sdiff_add_card_eq_card D.toSolo.xb
  rw [D.toSolo.bSize] at num
  have sub : D.V ⊆ B \ D.K := fun _ h =>
    Finset.mem_sdiff.mpr ⟨D.Vsub h,(Finset.mem_sdiff.mp h).2⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset D.kB,D.kSize,D.toSolo.bSize] at le
  have less := Finset.card_le_card (Finset.erase_subset z (D.V.erase y))
  rw [Finset.card_erase_of_mem D.yV] at less
  have m6 := D.width
  unfold W
  omega

theorem wStrict (zv : z ∈ D.V) : D.W.card + 4 ≤ m := by
  have sub : D.V ⊆ B \ D.K := fun _ h =>
    Finset.mem_sdiff.mpr ⟨D.Vsub h,(Finset.mem_sdiff.mp h).2⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset D.kB,D.kSize,D.toSolo.bSize] at le
  have zy : z ∈ D.V.erase y := Finset.mem_erase.mpr ⟨(edgeNe G D.yz).symm,zv⟩
  unfold W
  rw [Finset.card_erase_of_mem zy,Finset.card_erase_of_mem D.yV]
  have m6 := D.width
  omega

theorem cleanMate {r s} (rv : r ∈ D.V) (ry : r ≠ y) (sb : s ∈ B) (sy : s ≠ y)
    (rs : G.adj r s = true) : r ∈ D.W := by
  apply Finset.mem_erase.mpr
  refine ⟨?_,Finset.mem_erase.mpr ⟨ry,rv⟩⟩
  intro e
  subst r
  exact sy (D.vThin rv _ _ rs ((G.symm _ _).trans D.yz)
    (D.cut.toRule.swap.out sb) (D.cut.toRule.swap.out D.yB))

theorem partner (all : D.toSolo.X ⊆ D.toSolo.T) {a b r}
    (ha : D.Regular a) (hb : D.Regular b) (ne : a ≠ b) (miss : G.adj a b ≠ true)
    (hr : r ∈ blocks G A D.V a b) : r ∈ D.W ∧ ∃ s ∈ D.W, G.adj r s = true := by
  obtain ⟨rv,d,ra,rb⟩ := Finset.mem_filter.mp hr
  have br := D.Vsub rv
  have ry := (D.contact all ha br ra).2
  have rx : r ≠ x := by intro e; subst r; exact D.cut.toRule.out D.xA br
  have high := D.toSolo.heavy r (D.toSolo.bHigh br) (by rw [D.fa,Finset.mem_singleton]; exact rx)
    (by rw [D.fb,Finset.mem_singleton]; exact ry)
  let N := nbr G A r
  let F : Nodes n := {a,b}
  have three : N.card = 3 := d
  have two : F.card = 2 := by simp [F,ne]
  have sub : F ⊆ N :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨D.Usub ha.1,ra⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨D.Usub hb.1,rb⟩))
  have small : edgeCount G N ≤ 2 := (thinTriple three sub two.ge (by
    intro i hi j hj
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · simp [G.loopless]
    · exact miss
    · rw [G.symm]; exact miss
    · simp [G.loopless])).1
  have pos : ∃ s ∈ B, G.adj r s = true := by
    by_contra none
    have inc : nbr G Finset.univ r ⊆ N := by
      intro c hc
      have rc := (Finset.mem_filter.mp hc).2
      have ch := D.toSolo.highOnly (D.toSolo.bHigh br) (D.toSolo.bOff br) c rc
      rw [←D.cut.cover] at ch
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_union.mp ch).resolve_right fun cb => none ⟨c,cb,rc⟩,rc⟩
    have low := (edgeMono G inc).trans small
    rw [←trueRank] at low
    omega
  obtain ⟨s,sb,rs⟩ := pos
  have pay := (D.vThin rv).split (D.cut.toRule.swap.out sb) rs
  change G.trianglesAt r = edgeCount G N + degreeOn G N s at pay
  have hit : (G.adj s a = true ∨ G.adj s b = true) := by
    by_contra no
    have inc : nbr G N s ⊆ N \ F := by
      intro c h
      obtain ⟨cn,sc⟩ := Finset.mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨cn,?_⟩
      intro f
      rcases Finset.mem_insert.mp f with e|e
      · subst c; exact no (Or.inl sc)
      have eq := Finset.mem_singleton.mp e
      subst c; exact no (Or.inr sc)
    have low := Finset.card_le_card inc
    rw [Finset.card_sdiff_of_subset sub,three,two] at low
    change degreeOn G N s ≤ 3 - 2 at low
    omega
  have sx : s ∈ D.V ∧ s ≠ y :=
    hit.elim (D.contact all ha sb) (D.contact all hb sb)
  exact ⟨D.cleanMate rv ry sb sx.2 rs,s,
    D.cleanMate sx.1 sx.2 br ry ((G.symm _ _).trans rs),rs⟩

theorem pairCost (all : D.toSolo.X ⊆ D.toSolo.T) {a b c}
    (ha : D.Regular a) (hb : D.Regular b) (ne : a ≠ b) (miss : G.adj a b ≠ true)
    (cb : c ∈ B) (ca : G.adj c a = true) (cc : G.adj c b = true) : 4 ≤ D.W.card := by
  obtain ⟨r,hr,s,hs,sr,no⟩ := D.twoBlocks all ha hb ne miss cb ca cc
  obtain ⟨rw',i,iw,ri⟩ := D.partner all ha hb ne miss hr
  obtain ⟨sw,j,jw,sj⟩ := D.partner all ha hb ne miss hs
  have wv : D.W ⊆ D.V := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have rb := D.Vsub (wv rw')
  have sb := D.Vsub (wv sw)
  have rj : r ≠ j := fun eq => no (eq.symm ▸ sj)
  have si : s ≠ i := fun eq => no ((G.symm _ _).trans (show G.adj r s = true from eq.symm ▸ ri))
  have ij : i ≠ j := by
    intro e
    subst i
    exact sr (D.vThin (wv jw) _ _ ((G.symm _ _).trans sj) ((G.symm _ _).trans ri)
      (D.cut.toRule.swap.out sb) (D.cut.toRule.swap.out rb))
  have sub : ({r,s,i,j} : Nodes n) ⊆ D.W :=
    Finset.insert_subset rw' (Finset.insert_subset sw (Finset.insert_subset iw
      (Finset.singleton_subset_iff.mpr jw)))
  have le := Finset.card_le_card sub
  simpa [sr.symm,edgeNe G ri,rj,si,edgeNe G sj,ij] using le

#print axioms partner
#print axioms pairCost
end Frame
end Formal384b.Anchored.Mixed
