module

public import HAnchorDoubleRich
public import HAnchorSinglePools
public import HAnchorLeavesDec12

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

def Hot := D.Ctr.filter fun y => 2 ≤ degreeOn G B y
def High := D.Ctr.filter fun y => 2*m-4 < G.trianglesAt y

include D

theorem thinCenter {y} (yc : y ∈ D.Ctr) (low : degreeOn G B y ≤ 1) :
    Thin G (nbr G A y) y := by
  have yb := D.ctrB yc
  have eq := D.toSolo.total (D.toSolo.bHigh yb) (D.toSolo.bOff yb)
  have dA := degreeOff G A y
  have thin : Thin G A y := (thinOff _ _ _).mpr (by omega)
  exact thin.restrict (fun w wa yw => Finset.mem_filter.mpr ⟨wa,yw⟩)

theorem fewEdges (quiet : ¬ D.Special.Nonempty) {y} (yc : y ∈ D.Ctr) :
    edgeCount G (nbr G A y) ≤ 2 := by
  let N := nbr G A y
  have sub : N.erase a ⊆ A.erase a := fun _ h =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
      (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1⟩
  have cut := FreeEar.count_active G (N.erase a) {p,q} (by
    intro x hx w hw xw
    obtain ⟨ne,hit⟩ := Finset.mem_erase.mp hx
    obtain ⟨xa,yx⟩ := Finset.mem_filter.mp hit
    by_contra out
    have zero := D.spareZero quiet xa out ne yc ((G.symm _ _).trans yx)
    have pos : 0 < degreeOn G (A.erase a) x :=
      Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨sub hw,xw⟩⟩
    omega)
  have small := edgeBound G ({p,q} : Nodes n)
  rw [show ({p,q} : Nodes n).card = 2 by simp [D.ne]] at small
  have an : a ∈ N := Finset.mem_filter.mpr ⟨D.aa,(G.symm _ _).trans ((D.centers y).mp yc).2⟩
  have one := (degreeMono G (show N ⊆ A from Finset.filter_subset _ _) a).trans D.aOne.le
  change edgeCount G N ≤ 2
  rw [edgeErase G an]
  omega

theorem hotCap : D.Hot.card ≤ 2 := (Finset.card_filter_le _ _).trans D.ctrSize.le
theorem highCap : D.High.card ≤ 2 := (Finset.card_filter_le _ _).trans D.ctrSize.le

theorem quietHot (notRich : ¬ D.Rich) (quiet : ¬ D.Special.Nonempty) :
    D.Hot.card ≤ 1 := by
  by_contra many
  have all : D.Hot = D.Ctr := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [D.ctrSize]; omega)
  exact notRich ⟨quiet,fun y yc => (Finset.mem_filter.mp (show y ∈ D.Hot by rwa [all])).2⟩

theorem intruderCheap (intr : D.Special.Nonempty) : D.High.card = 0 := by
  obtain ⟨x,hx⟩ := intr
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨yc,high⟩ := Finset.mem_filter.mp hy
  have cheap := D.specialRank hx yc
  have width := D.width
  omega

theorem localHot (notRich : ¬ D.Rich) : D.Hot.card ≤ 1 + D.Special.card := by
  by_cases intr : D.Special.Nonempty
  · have pos := Finset.card_pos.mpr intr
    have hot := D.hotCap
    omega
  exact (D.quietHot notRich intr).trans (Nat.le_add_right _ _)

theorem localCap : D.High.card + D.Special.card ≤ 2 := by
  by_cases intr : D.Special.Nonempty
  · have lo := D.intruderCheap intr
    have few := D.fewSpecial
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp intr, Finset.card_empty,Nat.add_zero]
  exact D.highCap

variable (K : Frame m G t p q d v e f A B)
include K

theorem thinCheap (ne : a ≠ d) (quiet : ¬ D.Special.Nonempty) {y}
    (yc : y ∈ D.Ctr) (low : degreeOn G B y ≤ 1) : G.trianglesAt y ≤ 2*m-4 := by
  have bound := (D.thinCenter yc low).bound
  have few := D.fewEdges quiet yc
  have sub : nbr G A y ⊆ A.erase d := by
    intro x hx
    obtain ⟨xa,yx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_erase.mpr ⟨?_,xa⟩
    intro eq
    subst x
    exact Finset.disjoint_left.mp (D.separated K ne) yc
      ((K.centers y).mpr ⟨D.ctrB yc,(G.symm _ _).trans yx⟩)
  have le := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem K.aa,D.toSolo.aSize] at le
  have width := D.width
  omega

theorem localHigh (ne : a ≠ d) (notRich : ¬ D.Rich) : D.High.card + D.Special.card ≤ 1 := by
  by_cases intr : D.Special.Nonempty
  · have lo := D.intruderCheap intr
    have few := D.fewSpecial
    omega
  have sub : D.High ⊆ D.Hot := by
    intro y hy
    obtain ⟨yc,high⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨yc,?_⟩
    by_contra low
    exact Nat.not_le.mpr high (D.thinCheap K ne intr yc (by omega))
  rw [Finset.not_nonempty_iff_eq_empty.mp intr,Finset.card_empty,Nat.add_zero]
  exact (Finset.card_le_card sub).trans (D.quietHot notRich intr)

theorem bothLimit (ne : a ≠ d) :
    D.Hot.card + K.Hot.card + D.X.card ≤ 4 ∧
    D.High.card + K.High.card + D.X.card + D.Special.card + K.Special.card ≤ 3 := by
  have count : D.Special.card + K.Special.card ≤ 1 := by
    by_cases intr : D.Special.Nonempty
    · rw [Finset.not_nonempty_iff_eq_empty.mp (D.loneIntruder K ne intr),Finset.card_empty,
        Nat.add_zero]
      exact D.fewSpecial
    rw [Finset.not_nonempty_iff_eq_empty.mp intr,Finset.card_empty,Nat.zero_add]
    exact K.fewSpecial
  by_cases left : D.Rich
  · obtain ⟨_,_,_,_,noX⟩ := D.richBlock K ne left
    have noR := D.oneRich K ne left
    have l := D.hotCap
    have r := K.localHot noR
    have lv := D.localCap
    have rv := K.localHigh D ne.symm noR
    omega
  have r1 := D.localHot left
  have r2 := D.localHigh K ne left
  by_cases right : K.Rich
  · obtain ⟨_,_,_,_,noX⟩ := K.richBlock D ne.symm right
    have zero : D.X.card = 0 := noX
    have l := K.hotCap
    have lv := K.localCap
    omega
  have x0 := D.xCap
  have l1 := K.localHot right
  have l2 := K.localHigh D ne.symm right
  omega

#print axioms thinCheap
#print axioms bothLimit

end Frame
end Formal384b.Anchored.DoubleA
