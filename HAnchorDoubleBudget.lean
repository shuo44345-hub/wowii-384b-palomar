module

public import HAnchorDoubleCost

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

open SingleA.Frame (smallPool)

def P (_ : Frame m G t p q a u b c A B) : Nodes n := A \ flimsy G A B {p,q}

include D

theorem pa : D.P ⊆ A := Finset.sdiff_subset

theorem roots : ({p,q} : Nodes n) ⊆ D.P := by
  intro x h
  exact Finset.mem_sdiff.mpr ⟨D.cut.left h,fun f => (Finset.mem_sdiff.mp (Finset.mem_filter.mp f).1).2 h⟩

theorem pSize : D.P.card = m-1 := by
  have sub : flimsy G A B {p,q} ⊆ A :=
    fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  rw [P,Finset.card_sdiff_of_subset sub,D.pairSize,D.toSolo.aSize]
  omega

theorem pBound : edgeCount G D.P ≤ m-2 := by
  have width := D.width
  have size := D.pSize
  have bound := smallPool G D.P {p,q} 2 (by omega) (by simp [D.ne]) (by
    intro x xp off
    exact (D.thin (D.pa xp) off).internal (D.cut.apart.mono_left D.pa))
  omega

theorem notFull {z} (zc : z ∈ D.Ctr) (full : ∀ x ∈ D.P, G.adj z x = true) :
    edgeCount G D.P ≤ 2 := by
  obtain ⟨V,vp,free,active,_,bound⟩ := leaves G D.P {p,q}
    (fun x xp off => (D.thin (D.pa xp) off).internal (D.cut.apart.mono_left D.pa))
  have sub : V ⊆ D.W := by
    intro x xv
    have xp := vp xv
    have xa := D.pa xp
    have off := free x xv
    have ne : x ≠ a := fun e => (Finset.mem_sdiff.mp xp).2 (e.symm ▸ D.fa)
    have pos := active x xv
    have un : x ≠ u := by
      intro e
      have ax : G.adj a x = true := e.symm ▸ D.ua.2
      obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
      obtain ⟨yp,xy⟩ := Finset.mem_filter.mp hy
      have eq := D.thin xa off y a xy ((G.symm _ _).trans ax)
        (D.cut.toRule.out (D.pa yp)) (D.cut.toRule.out D.aa)
      exact (Finset.mem_sdiff.mp yp).2 (eq.symm ▸ D.fa)
    exact D.toW xa off ne un (pos.trans (degreeMono G D.pa x))
  have seen : V ⊆ nbr G V z := fun x hx => Finset.mem_filter.mpr ⟨hx,full x (vp hx)⟩
  have many : V.card ≤ degreeOn G V z := Finset.card_le_card seen
  have one := D.sparseCtr zc sub
  have roots := edgeBound G ({p,q} : Nodes n)
  rw [show ({p,q} : Nodes n).card = 2 by simp [D.ne]] at roots
  omega

variable (K : Frame m G t p q d v e f A B)
include K

theorem quietB (ne : a ≠ d) {y} (yb : y ∈ B) (noX : y ∉ D.X)
    (left : y ∉ D.Ctr) (right : y ∉ K.Ctr) : Thin G D.P y := by
  have clear (x) (xf : x ∈ flimsy G A B {p,q}) : G.adj x y ≠ true := by
    rw [D.roster K ne,Finset.mem_insert,Finset.mem_singleton] at xf
    intro xy
    rcases xf with rfl|rfl
    · exact left ((D.centers _).mpr ⟨yb,xy⟩)
    exact right ((K.centers _).mpr ⟨yb,xy⟩)
  exact (D.toSolo.thinB _ yb noX clear).restrict (fun x xa yx =>
    Finset.mem_sdiff.mpr ⟨xa,fun xf => clear x xf ((G.symm _ _).trans yx)⟩)

theorem totalBudget (ne : a ≠ d) : edgeCount G B ≤ m+2 := by
  have width := D.width
  have size := D.toSolo.bSize
  have cap := (D.bothLimit K ne).1
  have add := Finset.card_union_le D.Hot K.Hot
  have all := Finset.card_union_le (D.Hot ∪ K.Hot) D.X
  have bound := smallPool G B ((D.Hot ∪ K.Hot) ∪ D.X) 4 (by omega) (by omega) (by
    intro y yb out
    by_contra many
    have act : 2 ≤ degreeOn G B y := by omega
    have noX : y ∉ D.X := fun h => out (Finset.mem_union_right _ h)
    have left : y ∉ D.Ctr := fun h => out (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,act⟩)))
    have right : y ∉ K.Ctr := fun h => out (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,act⟩)))
    exact many ((D.quietB K ne yb noX left right).internal (D.cut.apart.symm.mono_right D.pa)))
  omega

theorem sideBudget (ne : a ≠ d) : edgeCount G (B \ D.Ctr) ≤ m-2 := by
  have width := D.width
  have size : (B \ D.Ctr).card = m-2 := by
    rw [Finset.card_sdiff_of_subset D.ctrB,D.toSolo.bSize,D.ctrSize]
  have add := Finset.card_union_le K.Ctr D.X
  have kc := K.ctrSize
  have xc := D.xCap
  have bound := smallPool G (B \ D.Ctr) (K.Ctr ∪ D.X) 3 (by omega) (by omega) (by
    intro y yh out
    obtain ⟨yb,left⟩ := Finset.mem_sdiff.mp yh
    have noX : y ∉ D.X := fun h => out (Finset.mem_union_right _ h)
    have right : y ∉ K.Ctr := fun h => out (Finset.mem_union_left _ h)
    exact (D.quietB K ne yb noX left right).internal (D.cut.apart.symm.mono Finset.sdiff_subset D.pa))
  omega

#print axioms notFull
#print axioms totalBudget
#print axioms sideBudget

end Frame
end Formal384b.Anchored.DoubleA
