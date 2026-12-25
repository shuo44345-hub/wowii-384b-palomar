module

public import HAnchorSingleCrowd
public import HAnchorLightDec12

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

include D

theorem exceptionCap : D.exceptions.card ≤ 2 := by
  have c := D.exCard
  have e := D.eLe
  have t0 := D.tLe
  have x0 := D.xLe
  have l := D.lSize
  omega

theorem pBudget : edgeCount G D.P + 1 ≤ D.P.card := by
  have width := D.width
  have s := D.pSize
  have l := D.lSize
  have bound := smallPool G D.P D.exceptions 2 (by omega) D.exceptionCap
    (fun x xp out => (D.pLeaf _ xp out).internal (D.cut.apart.mono_left D.pa'))
  omega

theorem inY {z} (zb : z ∈ B) (out : z ∉ D.Ctr) (off : z ∉ D.X) :
    z ∈ D.Y := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨zb,out⟩,off⟩

theorem cleanB {z} (h : z ∈ D.Y) : Thin G A z := by
  apply D.toSolo.thinB _ (D.yb h) (Finset.mem_sdiff.mp h).2
  intro x hx adj
  rw [D.frag,Finset.mem_singleton] at hx
  subst x
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
    ((D.centers _).mpr ⟨D.yb h,adj⟩)

theorem bBudget (only : D.X.card ≤ 1) : edgeCount G B ≤ m := by
  have width := D.width
  have cnt := D.toSolo.bSize
  have add := Finset.card_union_le D.Ctr D.X
  have cc := D.ctrSize
  have bound := smallPool G B (D.Ctr ∪ D.X) 3 (by omega) (by omega) (by
    intro z zb out
    exact (D.cleanB (D.inY zb (fun h => out (Finset.mem_union_left _ h))
      (fun h => out (Finset.mem_union_right _ h)))).internal D.cut.apart.symm)
  omega

theorem sideBudget (only : D.X.card ≤ 1) : edgeCount G (B \ D.Ctr) ≤ m-3 := by
  have width := D.width
  have size : (B \ D.Ctr).card = m-2 := by
    rw [Finset.card_sdiff_of_subset D.ctrB,D.toSolo.bSize,D.ctrSize]
  have bound := smallPool G (B \ D.Ctr) D.X 2 (by omega) (by omega) (by
    intro z zb out
    exact (D.cleanB (Finset.mem_sdiff.mpr ⟨zb,out⟩)).internal
      (D.cut.apart.symm.mono_left Finset.sdiff_subset))
  omega

theorem thinRank (only : D.X.card ≤ 1) {x} (xa : x ∈ A)
    (free : x ∉ ({p,q} : Nodes n)) (clear : x ∉ D.E) (ordinary : x ∉ D.Special) :
    G.trianglesAt x ≤ 2*m-4 := by
  have width := D.width
  have thin := D.toSolo.a_thin x xa free clear
  have b0 := D.bBudget only
  by_cases eq : x = a
  · subst x; have h := D.aRank; omega
  by_cases zero : degreeOn G A x = 0
  · have sub : nbr G Finset.univ x ⊆ B := by
      intro y hy
      have edge := (Finset.mem_filter.mp hy).2
      have hit := D.toSolo.highOnly (D.toSolo.aHigh xa) free _ edge
      rw [←D.cut.cover] at hit
      exact (Finset.mem_union.mp hit).resolve_left (fun ya =>
        (Nat.ne_of_gt (show 0 < degreeOn G A x from
          Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨ya,edge⟩⟩)) zero)
    rw [trueRank]
    exact (edgeMono G sub).trans (by omega)
  by_cases xu : x = u
  · subst x
    have out := D.cut.toRule.out D.aa
    rw [thin.split out ((G.symm _ _).trans D.ua.2)]
    have lo : nbr G B u ⊆ B := Finset.filter_subset _ _
    have e := edgeMono G lo
    have d := degreeMono G lo a
    have two := (D.toSolo.rankA a D.fa).2.1
    omega
  have one : degreeOn G A x = 1 := by have h := thin.internal D.cut.apart; omega
  have xw : x ∈ D.W := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨xa,free⟩,clear⟩,eq,xu,one⟩
  have small : Thin G (B \ D.Ctr) x := thin.restrict (fun y yb xy =>
    Finset.mem_sdiff.mpr ⟨yb,fun yc => ordinary (Finset.mem_filter.mpr
      ⟨xw,y,yc,(G.symm _ _).trans xy⟩)⟩)
  have lim := small.bound
  rw [Finset.card_sdiff_of_subset D.ctrB,D.toSolo.bSize,D.ctrSize] at lim
  have side := D.sideBudget only
  omega

theorem outside {x} (xa : x ∈ A) (out : x ∉ D.exceptions) :
    G.trianglesAt x ≤ m+1 ∨ (x ∉ ({p,q} : Nodes n) ∧ x ∉ D.E) := by
  by_cases pin : x ∈ ({p,q} : Nodes n)
  · have xl : x ∈ D.L := by
      by_contra miss
      exact out (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨pin,miss⟩))
    exact Or.inl (D.toSolo.lightRank D.tx x xl)
  exact Or.inr ⟨pin,fun h => out (Finset.mem_union_right _ h)⟩

#print axioms pBudget
#print axioms thinRank
#print axioms outside

end Frame
end Formal384b.Anchored.SingleA
