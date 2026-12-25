module

public import HAnchorDoubleRoot

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

def Rich := ¬ D.Special.Nonempty ∧ ∀ y ∈ D.Ctr, 2 ≤ degreeOn G B y
def Omit := A.erase a ∪ D.Ctr

include D

theorem dis : Disjoint (A.erase a) D.Ctr :=
  D.cut.apart.mono (Finset.erase_subset _ _) D.ctrB

theorem centerPaid (rich : D.Rich) {y} (yc : y ∈ D.Ctr) : 2 ≤ off G D.Omit y := by
  have yb := D.ctrB yc
  have ya := (G.symm _ _).trans ((D.centers _).mp yc).2
  have tot := D.toSolo.total (D.toSolo.bHigh yb) (D.toSolo.bOff yb)
  have min := rich.2 y yc
  have extra := degreeAdd G (A.erase a) a y (Finset.notMem_erase _ _)
  rw [Finset.insert_erase D.aa,bitBy G y a ya] at extra
  have one : degreeOn G D.Ctr y ≤ 1 := by
    have sub : nbr G D.Ctr y ⊆ D.Ctr.erase y := by
      intro z hz
      obtain ⟨zc,yz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨(edgeNe G yz).symm,zc⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem yc,D.ctrSize] at le
    exact le
  have eq := degreeOff G D.Omit y
  rw [Omit,degreeSum G _ _ D.dis] at eq
  unfold Omit
  omega

theorem rootPaid {r} (rp : r ∈ ({p,q} : Nodes n))
    (ok : nbr G B r ⊆ D.Ctr → G.adj r a = true) : 2 ≤ off G D.Omit r := by
  have rt := (G.symm _ _).trans ((D.toSolo.tipEdge r).mpr rp)
  have miss : t ∉ D.Omit := by
    intro h
    rcases Finset.mem_union.mp h with l|b
    · exact D.toSolo.tOut (D.toSolo.aHigh (Finset.mem_erase.mp l).2)
    exact D.toSolo.tOut (D.toSolo.bHigh (D.ctrB b))
  by_cases sub : nbr G B r ⊆ D.Ctr
  · have ne : a ≠ t := by intro e; exact D.toSolo.tOut (e ▸ D.toSolo.aHigh D.aa)
    apply twoGuards ne (ok sub) rt _ miss
    intro h
    rcases Finset.mem_union.mp h with l|b
    · exact Finset.notMem_erase _ _ l
    exact D.cut.toRule.out D.aa (D.ctrB b)
  obtain ⟨y,hy,out⟩ := Finset.not_subset.mp sub
  obtain ⟨yb,ry⟩ := Finset.mem_filter.mp hy
  have ne : y ≠ t := by intro e; exact D.toSolo.tOut (e ▸ D.toSolo.bHigh yb)
  apply twoGuards ne ry rt _ miss
  intro h
  exact D.cut.toRule.out (Finset.mem_erase.mp ((Finset.mem_union.mp h).resolve_right out)).2 yb

theorem spareZero (quiet : ¬ D.Special.Nonempty) {x} (xa : x ∈ A)
    (off : x ∉ ({p,q} : Nodes n)) (ne : x ≠ a) {y} (yc : y ∈ D.Ctr)
    (xy : G.adj x y = true) : degreeOn G (A.erase a) x = 0 := by
  by_contra nonzero
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < degreeOn G (A.erase a) x by omega)
  obtain ⟨za,xz⟩ := Finset.mem_filter.mp hz
  obtain ⟨ne',zA⟩ := Finset.mem_erase.mp za
  have diff : x ≠ u := by
    intro e
    have ax : G.adj a x = true := e.symm ▸ D.ua.2
    exact ne' (D.thin xa off z a xz ((G.symm _ _).trans ax) (D.cut.toRule.out zA)
      (D.cut.toRule.out D.aa))
  have one : 1 ≤ degreeOn G A x := Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨zA,xz⟩⟩
  exact quiet ⟨x,Finset.mem_filter.mpr ⟨D.toW xa off ne diff one,y,yc,(G.symm _ _).trans xy⟩⟩

variable (K : Frame m G t p q d v e f A B)
include K

theorem ordinaryPaid (ne : a ≠ d) (rich : D.Rich) {x} (h : x ∈ A.erase a)
    (offR : x ∉ ({p,q} : Nodes n)) : 2 ≤ off G D.Omit x := by
  obtain ⟨diff,xa⟩ := Finset.mem_erase.mp h
  have eq := degreeOff G D.Omit x
  rw [Omit,degreeSum G _ _ D.dis] at eq
  unfold Omit
  by_cases none : degreeOn G D.Ctr x = 0
  · have low := D.toSolo.aSafe xa
    have old := degreeOff G A x
    have upper := degreeMono G (Finset.erase_subset a A) x
    omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < degreeOn G D.Ctr x by omega)
  obtain ⟨yc,xy⟩ := Finset.mem_filter.mp hy
  have zero := D.spareZero rich.1 xa offR diff yc xy
  have free : x ∉ flimsy G A B {p,q} := by
    rw [D.roster K ne,Finset.mem_insert,Finset.mem_singleton]
    intro either
    have e := either.resolve_left diff
    exact Finset.disjoint_left.mp (D.separated K ne) yc
      ((K.centers _).mpr ⟨D.ctrB yc,e ▸ xy⟩)
  have floor := D.fourth (D.toSolo.aHigh xa) free
  have deg : 4 ≤ G.degree x := by
    by_contra small
    have upper := G.two_mul_trianglesAt_le_degree_product x
    have prod := Nat.mul_le_mul (show G.degree x ≤ 3 by omega) (show G.degree x-1 ≤ 2 by omega)
    omega
  have two : degreeOn G D.Ctr x ≤ 2 := (Finset.card_filter_le _ _).trans D.ctrSize.le
  omega

theorem richBlock (ne : a ≠ d) (rich : D.Rich) :
    ∃ r ∈ ({p,q} : Nodes n), G.trianglesAt r = 4 ∧ nbr G B r = D.Ctr ∧ D.X.card = 0 := by
  by_contra no
  have small := D.toSolo.small D.Omit (by
    intro x hx
    rcases Finset.mem_union.mp hx with l|r
    · by_cases root : x ∈ ({p,q} : Nodes n)
      · apply D.rootPaid root
        intro sub
        by_contra miss
        exact no ⟨x,root,D.rootSmall rich.1 root sub (Or.inl miss)⟩
      exact D.ordinaryPaid K ne rich l root
    exact D.centerPaid rich r)
  rw [Omit,Finset.card_union_of_disjoint D.dis,Finset.card_erase_of_mem D.aa,
    D.toSolo.aSize,D.ctrSize] at small
  omega

theorem oneRich (ne : a ≠ d) (rich : D.Rich) : ¬ K.Rich := by
  intro other
  obtain ⟨r,rp,four,rc,_⟩ := D.richBlock K ne rich
  obtain ⟨s,sp,four',sc,_⟩ := K.richBlock D ne.symm other
  have eq := D.C.unique (D.toSolo.aHigh (D.cut.left rp)) (D.toSolo.aHigh (D.cut.left sp))
    (four.trans four'.symm)
  subst s
  have both := rc.symm.trans sc
  have bc : b ∈ D.Ctr := by simp [Ctr]
  exact Finset.disjoint_left.mp (D.separated K ne) bc (both ▸ bc)

#print axioms ordinaryPaid
#print axioms richBlock
#print axioms oneRich

end Frame
end Formal384b.Anchored.DoubleA
