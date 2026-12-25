module

public import HAnchorMixedSnapDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B C : Nodes n} {t p q x u y z : Fin n}

namespace Frame
variable (D : Frame m G t p q x u y z A B)
include D

theorem iaSmall : D.IA.card ≤ 1 :=
  Finset.card_le_one.mpr (fun _ ha _ hb => D.fanA.unique (D.iaProfile ha) (D.iaProfile hb))

theorem ibSmall : D.IB.card ≤ 1 :=
  Finset.card_le_one.mpr (fun _ ha _ hb => D.fanB.unique (D.ibProfile ha) (D.ibProfile hb))

theorem iaHit (h : D.IA.Nonempty) :
    Disjoint D.K D.toSolo.X ∧ ∀ b ∈ D.K, G.trianglesAt b ≤ 7 := by
  obtain ⟨a,ha⟩ := h
  have data := D.iaProfile ha
  have ap := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1).2
  have clear : Disjoint D.K D.toSolo.X := by
    apply Finset.disjoint_left.mpr
    intro b bk bx
    obtain ⟨r,rl,eq⟩ := D.toSolo.witness bx
    have pin := (Finset.mem_filter.mp rl).1
    have hit : b ∈ nbr G B r := by rw [eq]; simp
    have br := (G.symm _ _).trans (Finset.mem_filter.mp hit).2
    have mem : r ∈ nbr G A b := Finset.mem_filter.mpr ⟨D.toSolo.la rl,br⟩
    rw [data.rows b bk,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
    have ru : r = u :=
      (mem.resolve_left (fun e => D.xOut (e ▸ pin))).resolve_right (fun e => ap (e ▸ pin))
    subst r
    have sub : D.K ⊆ nbr G B u := by
      intro s sk
      have seen : u ∈ nbr G A s := by rw [data.rows s sk]; simp
      exact Finset.mem_filter.mpr ⟨D.kB sk,(G.symm _ _).trans (Finset.mem_filter.mp seen).2⟩
    have le := Finset.card_le_card sub
    rw [D.kSize,eq,Finset.card_singleton] at le
    omega
  refine ⟨clear,?_⟩
  intro b bk
  apply D.fanA.cheap data bk
  have d := data.low b bk
  have strict := D.toSolo.strictB b (D.kB bk) (Finset.disjoint_left.mp clear bk)
  have total := D.toSolo.total (D.toSolo.bHigh (D.kB bk)) (D.toSolo.bOff (D.kB bk))
  omega

theorem ibHit (h : D.IB.Nonempty) :
    Disjoint D.R ({p,q} : Nodes n) ∧ ∀ a ∈ D.R, G.trianglesAt a ≤ 7 := by
  obtain ⟨b,hb⟩ := h
  have data := D.ibProfile hb
  have clear : Disjoint D.R ({p,q} : Nodes n) := by
    apply Finset.disjoint_left.mpr
    intro a ar pin
    have card : (nbr G B a).card = 3 := data.low a ar
    obtain ⟨bv,by',bz,act,hit⟩ := Finset.mem_filter.mp hb
    have bx := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp bv).1).2
    have miss : G.adj y b ≠ true := by
      intro edge
      have mem : b ∈ nbr G B y := Finset.mem_filter.mpr ⟨D.Vsub bv,edge⟩
      rw [D.by',Finset.mem_singleton] at mem
      exact bz mem
    have alt : ∃ r ∈ D.R, r ≠ a := by
      have pos : 0 < (D.R.erase a).card := by rw [Finset.card_erase_of_mem ar,D.rSize]; decide
      obtain ⟨r,hr⟩ := Finset.card_pos.mp pos
      exact ⟨r,(Finset.mem_erase.mp hr).2,(Finset.mem_erase.mp hr).1⟩
    obtain ⟨r,rR,rne⟩ := alt
    have rb : b ∈ nbr G B r := by rw [data.rows r rR]; simp
    obtain ⟨i,ir,ne,block⟩ := D.toSolo.reverseExchange y b r D.yB (D.Vsub bv) (D.rA rR)
      D.yOut bx by'.symm miss D.yOne.ge act ((G.symm _ _).trans (Finset.mem_filter.mp rR).2)
      (Finset.mem_filter.mp rb).2
    rcases block with ⟨frag,e,_⟩|⟨eq,iy,_,_⟩
    · rw [D.fa,Finset.mem_singleton] at frag
      subst i
      exact (Finset.mem_sdiff.mp bv).2
        (Finset.mem_filter.mpr ⟨D.Vsub bv,e.resolve_left D.miss⟩)
    have iR : i ∈ D.R := Finset.mem_filter.mpr ⟨ir,(G.symm _ _).trans iy⟩
    rw [D.fanB.pair ar rR rne,Finset.mem_insert,Finset.mem_singleton] at iR
    have ia := iR.resolve_left ne
    subst i
    rw [D.toSolo.rootOff a pin] at eq
    change degreeOn G B a = 3 at card
    omega
  refine ⟨clear,?_⟩
  intro a ar
  apply D.fanB.cheap data ar
  have d := data.low a ar
  have strict := D.toSolo.strictA a (D.rA ar) (Finset.disjoint_left.mp clear ar)
  have total := D.toSolo.total (D.toSolo.aHigh (D.rA ar)) (Finset.disjoint_left.mp clear ar)
  omega

#print axioms iaSmall
#print axioms ibSmall
#print axioms iaHit
#print axioms ibHit

end Frame
end Formal384b.Anchored.Mixed
