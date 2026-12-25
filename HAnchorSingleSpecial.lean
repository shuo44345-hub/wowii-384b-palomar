module

public import HAnchorSingleSwap
public import HAnchorIncidence

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

include D

theorem notAnchor (clear : a ∉ D.E) {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) : y ∉ D.X := by
  intro yX
  obtain ⟨r,rl,eq⟩ := D.witness yX
  have pin := (Finset.mem_filter.mp rl).1
  have hit : y ∈ nbr G B r := by rw [eq]; simp
  have yr := (G.symm _ _).trans (Finset.mem_filter.mp hit).2
  have mem : r ∈ nbr G A y := Finset.mem_filter.mpr ⟨D.la rl,yr⟩
  rw [D.profile clear xs yc] at mem
  have xa := (D.leaf (Finset.mem_filter.mp xs).1).1
  have eqr : r = u := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    exact (mem.resolve_left (fun e => D.afree (e ▸ pin))).resolve_right (fun e => xa (e ▸ pin))
  have alt : (D.Ctr.erase y).card = 1 := by rw [Finset.card_erase_of_mem yc,D.ctrSize]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (D.Ctr.erase y).card by omega)
  obtain ⟨ne,zc⟩ := Finset.mem_erase.mp hz
  have rz : r ∈ nbr G A z := by rw [D.profile clear xs zc,eqr]; simp
  have zr : z ∈ nbr G B r := Finset.mem_filter.mpr
    ⟨D.ctrB zc,(G.symm _ _).trans (Finset.mem_filter.mp rz).2⟩
  rw [eq,Finset.mem_singleton] at zr
  exact ne zr

/-- The center has at most five neighbors. Its neighbor a sees
    only u among them, so deleting a leaves at most six link edges. -/
theorem specialRank (clear : a ∉ D.E) {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) : G.trianglesAt y ≤ 7 := by
  have h := D.toSolo.strictB y (D.ctrB yc) (D.notAnchor clear xs yc)
  have cross := ((D.allThree clear xs).1 _ yc).1
  have total := D.toSolo.total (D.toSolo.bHigh (D.ctrB yc)) (D.toSolo.bOff (D.ctrB yc))
  let N := nbr G Finset.univ y
  have an : a ∈ N := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(G.symm _ _).trans ((D.centers y).mp yc).2⟩
  have deg : N.card ≤ 5 := by
    change degreeOn G Finset.univ y ≤ 5
    rw [degreeAll]
    omega
  have rest := edgeBound G (N.erase a)
  rw [Finset.card_erase_of_mem an] at rest
  have cap := Nat.mul_le_mul (show N.card-1 ≤ 4 by omega) (show N.card-1-1 ≤ 3 by omega)
  have uniq : nbr G N a ⊆ ({u} : Nodes n) := by
    intro w hw
    obtain ⟨wn,aw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_singleton.mpr (D.commonU clear xs yc aw (Finset.mem_filter.mp wn).2)
  have one : degreeOn G N a ≤ 1 :=
    (Finset.card_le_card uniq).trans (Finset.card_singleton u).le
  rw [trueRank]
  change edgeCount G N ≤ 7
  rw [edgeErase G an]
  omega

theorem sparseCtr (clear : a ∉ D.E) {z} (zc : z ∈ D.Ctr)
    {V : Nodes n} (sub : V ⊆ D.W) : degreeOn G V z ≤ 1 := by
  have incl : nbr G V z ⊆ D.Special := by
    intro x hx
    obtain ⟨xv,zx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨sub xv,z,zc,zx⟩
  exact (Finset.card_le_card incl).trans (D.fewSpecial clear)

theorem pairBlocks {x w y} (xw : x ∈ D.W) (ww : w ∈ D.W)
    (ne : x ≠ w) (miss : G.adj x w ≠ true) (yb : y ∈ B)
    (yx : G.adj y x = true) (yw : G.adj y w = true) :
    2 ≤ (blocks G A B x w).card := by
  obtain ⟨xp,xe,_,_,dx⟩ := D.leaf xw
  obtain ⟨wp,we,_,_,dw⟩ := D.leaf ww
  have more (i) (ib : i ∈ B) (ix : G.adj i x = true) (iw : G.adj i w = true) :
      ∃ z ∈ blocks G A B x w, z ≠ i := by
    obtain ⟨z,zb,zi,_,h⟩ := D.toSolo.exchange x w i (D.wa xw) (D.wa ww) ib xp wp ne
      miss dx.ge dw.ge ix iw D.stable
    rcases h with ⟨two,zx|zw⟩|hit
    · exact False.elim (D.noTight (D.wa xw) xp xe zb two zx)
    · exact False.elim (D.noTight (D.wa ww) wp we zb two zw)
    exact ⟨z,Finset.mem_filter.mpr ⟨zb,hit⟩,zi⟩
  obtain ⟨i,hi,_⟩ := more y yb yx yw
  obtain ⟨ib,_,ix,iw⟩ := Finset.mem_filter.mp hi
  obtain ⟨j,hj,ne⟩ := more i ib ix iw
  exact Finset.one_lt_card.mpr ⟨j,hj,i,hi,ne⟩

#print axioms specialRank
#print axioms pairBlocks

end Frame
end Formal384b.Anchored.SingleA
