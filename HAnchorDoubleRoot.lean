module

public import HAnchorDoubleSwap

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

open EarMatching H11Reserve
include D

theorem rootNear (quiet : ¬ D.Special.Nonempty) {r} (rp : r ∈ ({p,q} : Nodes n))
    (only : nbr G B r ⊆ D.Ctr) :
    nbr G A r ⊆ insert a (({p,q} : Nodes n).erase r) := by
  intro x h
  obtain ⟨xa,rx⟩ := Finset.mem_filter.mp h
  apply Finset.mem_insert.mpr
  by_cases pin : x ∈ ({p,q} : Nodes n)
  · exact Or.inr (Finset.mem_erase.mpr ⟨(edgeNe G rx).symm,pin⟩)
  left
  by_contra ne
  have ra := D.cut.left rp
  have xr := (G.symm _ _).trans rx
  have thin := D.thin xa pin
  have un : x ≠ u := by
    intro eq
    have ax : G.adj a x = true := eq.symm ▸ D.ua.2
    have ar := thin a r ((G.symm _ _).trans ax) xr
      (D.cut.toRule.out D.aa) (D.cut.toRule.out ra)
    exact D.afree (ar.symm ▸ rp)
  have pos : 1 ≤ degreeOn G A x := Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨ra,xr⟩⟩
  obtain ⟨y,xy,ry⟩ := D.C.paid x r xr
  have yb : y ∈ B := by
    by_contra miss
    exact edgeNe G ry (thin r y xr xy (D.cut.toRule.out ra) miss)
  exact quiet ⟨x,Finset.mem_filter.mpr ⟨D.toW xa pin ne un pos,y,
    only (Finset.mem_filter.mpr ⟨yb,ry⟩),(G.symm _ _).trans xy⟩⟩

theorem rootCore {r} (rp : r ∈ ({p,q} : Nodes n)) :
    G.trianglesAt r ≤ edgeCount G (nbr G (actualHigh G) r) + 1 := by
  have pin : r ∈ contacts G t := by rw [D.pair]; exact rp
  have thin : Thin G (actualHigh G) r := by
    intro i j ri rj io jo
    exact (uniqueLow D.C D.two pin i ri io).trans (uniqueLow D.C D.two pin j rj jo).symm
  have tr := (D.toSolo.tipEdge r).mpr rp
  rw [thin.split D.toSolo.tOut ((G.symm _ _).trans tr)]
  apply Nat.add_le_add_left
  let N := nbr G (actualHigh G) r
  have out : r ∉ nbr G N t := by simp [N,nbr,G.loopless]
  have le := degreeLower G t (insert r (nbr G N t)) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst y; exact tr
    exact (Finset.mem_filter.mp h).2)
  rw [Finset.card_insert_of_notMem out,D.two] at le
  change (nbr G N t).card ≤ 1
  omega

theorem rootSmall (quiet : ¬ D.Special.Nonempty) {r} (rp : r ∈ ({p,q} : Nodes n))
    (only : nbr G B r ⊆ D.Ctr)
    (alt : G.adj r a ≠ true ∨ degreeOn G B r ≤ 1) :
    G.trianglesAt r = 4 ∧ nbr G B r = D.Ctr ∧ D.X.card = 0 := by
  let P := ({p,q} : Nodes n).erase r
  have pc : P.card = 1 := by
    rw [show P = ({p,q} : Nodes n).erase r from rfl,Finset.card_erase_of_mem rp,
      show ({p,q} : Nodes n).card = 2 by simp [D.ne]]
  let N := nbr G (actualHigh G) r
  have cap := D.rootNear quiet rp only
  have core : G.trianglesAt r ≤ edgeCount G N + 1 := D.rootCore rp
  have size : N.card = (nbr G A r).card + (nbr G B r).card := by
    change degreeOn G (actualHigh G) r = degreeOn G A r + degreeOn G B r
    rw [← degreeSum G A B D.cut.apart,D.cut.cover]
  have rc := (Finset.card_le_card only).trans D.ctrSize.le
  have few : N.card ≤ 3 := by
    rcases alt with miss | light
    · have sub : nbr G A r ⊆ P := fun _ h => (Finset.mem_insert.mp (cap h)).resolve_left
        (fun e => miss (e ▸ (Finset.mem_filter.mp h).2))
      have one := Finset.card_le_card sub
      omega
    change (nbr G B r).card ≤ 1 at light
    have two := (Finset.card_le_card cap).trans (Finset.card_insert_le a P)
    omega
  have lo := D.rootRank rp
  have bound := edgeBound G N
  have prod := Nat.mul_le_mul few (show N.card - 1 ≤ 2 by omega)
  have eq : N.card = 3 := by
    by_contra miss
    have lim := Nat.mul_le_mul (show N.card ≤ 2 by omega) (show N.card - 1 ≤ 1 by omega)
    omega
  have clique := completeOfFull G N (by omega)
  have ah : nbr G A r ⊆ N := fun x h => Finset.mem_filter.mpr
    ⟨D.toSolo.aHigh (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have one : (nbr G A r).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have xy := clique x (ah hx) y (ah hy) ne
    have xr := (G.symm _ _).trans (Finset.mem_filter.mp hx).2
    have yr := (G.symm _ _).trans (Finset.mem_filter.mp hy).2
    have xa := (Finset.mem_filter.mp hx).1
    have ya := (Finset.mem_filter.mp hy).1
    have ra := D.cut.left rp
    have xp : x ∈ P := by
      apply (Finset.mem_insert.mp (cap hx)).resolve_left
      intro e
      subst x
      exact edgeNe G yr ((D.onlyMate ya xy).trans (D.onlyMate ra xr).symm)
    have yp : y ∈ P := by
      apply (Finset.mem_insert.mp (cap hy)).resolve_left
      intro e
      subst y
      exact edgeNe G xr ((D.onlyMate xa ((G.symm _ _).trans xy)).trans (D.onlyMate ra yr).symm)
    exact ne (Finset.card_le_one.mp pc.le x xp y yp)
  have rb : nbr G B r = D.Ctr :=
    Finset.eq_of_subset_of_card_le only (by rw [D.ctrSize]; omega)
  refine ⟨by omega,rb,?_⟩
  by_contra positive
  obtain ⟨z,zx⟩ := Finset.card_pos.mp (show 0 < D.X.card by omega)
  obtain ⟨s,sl,sz⟩ := D.witness zx
  have sp := (Finset.mem_filter.mp sl).1
  have sr : s ≠ r := by
    intro e
    subst s
    rw [rb] at sz
    have k := D.ctrSize
    rw [sz,Finset.card_singleton] at k
    omega
  have rs : G.adj r s = true := by
    obtain ⟨w,tw,rw'⟩ := D.C.paid t r ((D.toSolo.tipEdge r).mpr rp)
    have wt := (D.toSolo.tipEdge w).mp tw
    have wr := (edgeNe G rw').symm
    have ws : w = s := Finset.card_le_one.mp pc.le w
      (Finset.mem_erase.mpr ⟨wr,wt⟩) s (Finset.mem_erase.mpr ⟨sr,sp⟩)
    exact ws ▸ rw'
  have sn := ah (Finset.mem_filter.mpr ⟨D.cut.left sp,rs⟩)
  have sub : D.Ctr ⊆ nbr G B s := by
    intro y yc
    have yb := D.ctrB yc
    have hit := (Finset.mem_filter.mp (show y ∈ nbr G B r by rwa [rb])).2
    have yn : y ∈ N := Finset.mem_filter.mpr ⟨D.toSolo.bHigh yb,hit⟩
    have sy := clique s sn y yn (fun e => D.cut.toRule.out (D.cut.left sp) (e.symm ▸ yb))
    exact Finset.mem_filter.mpr ⟨yb,sy⟩
  have two := Finset.card_le_card sub
  rw [sz,D.ctrSize,Finset.card_singleton] at two
  omega

#print axioms rootNear
#print axioms rootSmall

end Frame
end Formal384b.Anchored.DoubleA
