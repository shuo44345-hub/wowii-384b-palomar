module

public import HAnchorTwinThinDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BFrame
variable (D : BFrame S f g)
include D

def Replace := B.erase f ∪ D.R

theorem split : Disjoint (B.erase f) D.R := S.cut.apart.symm.mono (Finset.erase_subset _ _) D.ra

theorem replaceCenter (thick : ∀ x ∈ D.R, 2 ≤ degreeOn G A x) {x} (xr : x ∈ D.R) :
    2 ≤ off G D.Replace x := by
  have few : degreeOn G D.R x ≤ 1 := by
    have sub : nbr G D.R x ⊆ D.R.erase x := by
      intro y h
      obtain ⟨yr,xy⟩ := Finset.mem_filter.mp h
      exact Finset.mem_erase.mpr ⟨(edgeNe G xy).symm,yr⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem xr,D.rSize] at le
    exact le
  have extra := degreeAdd G (B.erase f) f x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase D.fb,bitBy G _ _ (D.seen xr)] at extra
  have old := degreeSum G A B S.cut.apart x
  rw [S.cut.cover] at old
  have le := degreeMono G (Finset.subset_univ (actualHigh G)) x
  rw [degreeAll] at le
  have big := thick x xr
  have eq := degreeOff G D.Replace x
  rw [Replace,degreeSum G _ _ D.split] at eq
  unfold Replace
  omega

theorem loss (free : Disjoint D.R ({p,q} : Nodes n))
    (thick : ∀ x ∈ D.R, 2 ≤ degreeOn G A x) :
    ∃ i ∈ B.erase f, off G D.Replace i < 2 := by
  have sub : D.Replace ⊆ actualHigh G := Finset.union_subset
    ((Finset.erase_subset _ _).trans S.bHigh) (D.ra.trans S.aHigh)
  have clear (i) (h : i ∈ D.Replace) : i ∉ ({p,q} : Nodes n) := by
    rcases Finset.mem_union.mp h with e|r
    · exact S.bOff (Finset.mem_erase.mp e).2
    exact Finset.disjoint_left.mp free r
  by_contra no
  have small := S.smallFree _ sub clear (by
    intro i h
    rcases Finset.mem_union.mp h with e|r
    · exact le_of_not_gt (fun bad => no ⟨i,e,bad⟩)
    exact D.replaceCenter thick r)
  rw [Replace,Finset.card_union_of_disjoint D.split,Finset.card_erase_of_mem D.fb,S.bSize,
    D.rSize] at small
  omega

theorem pressure (quiet : ¬ ∃ w, D.Intruder w)
    (free : Disjoint D.R ({p,q} : Nodes n))
    (heavy : ∀ i ∈ B, i ≠ f → 1 ≤ degreeOn G D.R i → 4 ≤ G.degree i)
    (thick : ∀ x ∈ D.R, 2 ≤ degreeOn G A x) :
    ∃ i ∈ S.X, degreeOn G A i < 2 + degreeOn G D.R i := by
  obtain ⟨i,ib',small⟩ := D.loss free thick
  obtain ⟨ine,ib⟩ := Finset.mem_erase.mp ib'
  have old := degreeOff G B i
  rw [S.offB ib] at old
  have safe := S.bSafe ib
  rw [S.offB ib] at safe
  have le := degreeMono G (Finset.erase_subset f B) i
  have new := degreeOff G D.Replace i
  rw [Replace,degreeSum G _ _ D.split] at new
  unfold Replace at small
  have pos : 1 ≤ degreeOn G D.R i := by omega
  have cap : degreeOn G D.R i ≤ 2 := (Finset.card_filter_le _ _).trans D.rSize.le
  refine ⟨i,?_,by omega⟩
  by_contra ix
  have zero : degreeOn G (B.erase f) i = 0 := by
    apply FreeEar.isolated
    intro j h ij
    obtain ⟨jf,jb⟩ := Finset.mem_erase.mp h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    obtain ⟨xr,ix'⟩ := Finset.mem_filter.mp hx
    have ig := (D.restrictTouch quiet xr ((G.symm _ _).trans ix') ib ix jb ij).resolve_left ine
    subst i
    exact jf (S.quiet D.zero g ib ix j f ij ((G.symm _ _).trans D.fg)
      (S.cut.toRule.swap.out jb) (S.cut.toRule.swap.out D.fb))
  have high := heavy i ib ine pos
  omega

#print axioms loss
#print axioms pressure

end BFrame
end Formal384b.Anchored
