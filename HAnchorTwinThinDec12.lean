module

public import HAnchorTwinPoolReviewDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BFrame
variable (D : BFrame S f g)
include D

/-- An active B neighbor of a center that is not anchored must
    be either the designated fragile vertex or its mate. -/
theorem restrictTouch (quiet : ¬ ∃ w, D.Intruder w) {x i j} (xr : x ∈ D.R)
    (xi : G.adj x i = true) (ib : i ∈ B) (ix : i ∉ S.X)
    (jb : j ∈ B) (ij : G.adj i j = true) : i = f ∨ i = g := by
  by_cases e : i = f
  · exact Or.inl e
  right
  by_contra ne
  have inV : i ∈ D.V := Finset.mem_erase.mpr ⟨ne,Finset.mem_sdiff.mpr ⟨ib,ix⟩⟩
  have active : 1 ≤ degreeOn G B i := Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨jb,ij⟩⟩
  exact quiet ⟨i,inV,e,active,x,xr,xi⟩

theorem oneLink (quiet : ¬ ∃ w, D.Intruder w) (cap : S.X.card ≤ 1)
    {x} (xr : x ∈ D.R) : edgeCount G (nbr G B x) ≤ 1 := by
  have bound := FreeEar.count_active G (nbr G B x) {f,g} (by
    intro i hi j hj ij
    obtain ⟨ib,xi⟩ := Finset.mem_filter.mp hi
    obtain ⟨jb,xj⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_insert,Finset.mem_singleton]
    by_cases ix : i ∈ S.X
    · have jx : j ∉ S.X := fun h => edgeNe G ij (Finset.card_le_one.mp cap _ ix _ h)
      have ji := (G.symm _ _).trans ij
      rcases D.restrictTouch quiet xr xj jb jx ib ji with jf|jg
      · subst j
        have hit : i ∈ nbr G B f := Finset.mem_filter.mpr ⟨ib,ji⟩
        rw [D.mate,Finset.mem_singleton] at hit
        exact Or.inr hit
      subst j
      exact Or.inl (S.quiet D.zero g jb jx i f ji ((G.symm _ _).trans D.fg)
        (S.cut.toRule.swap.out ib) (S.cut.toRule.swap.out D.fb))
    exact D.restrictTouch quiet xr xi ib ix jb ij)
  have small := edgeBound G ({f,g} : Nodes n)
  rw [show ({f,g} : Nodes n).card = 2 by simp [D.ne]] at small
  omega

theorem rankOneMate (quiet : ¬ ∃ w, D.Intruder w) (cap : S.X.card ≤ 1)
    {x} (xr : x ∈ D.R) (free : x ∉ ({p,q} : Nodes n))
    (thin : degreeOn G A x ≤ 1) : G.trianglesAt x ≤ 1 + (nbr G B x).card := by
  have tot := S.total (S.aHigh (D.ra xr)) free
  have old := degreeOff G B x
  have low : Thin G B x := (thinOff _ _ _).mpr (by omega)
  have small : Thin G (nbr G B x) x := low.restrict
    (fun y yb xy => Finset.mem_filter.mpr ⟨yb,xy⟩)
  exact small.bound.trans (Nat.add_le_add_right (D.oneLink quiet cap xr) _)

variable (K : BFrame S c v)
include K

theorem thinBound (quiet : ¬ ∃ w, D.Intruder w) (cap : S.X.card ≤ 1)
    (dis : Disjoint D.R K.R) {x} (xr : x ∈ D.R) (free : x ∉ ({p,q} : Nodes n))
    (thin : degreeOn G A x ≤ 1) :
    G.trianglesAt x ≤ m ∧ (v ∉ S.X → v ≠ f → v ≠ g → G.trianglesAt x ≤ m-1) := by
  have low := D.rankOneMate quiet cap xr free thin
  have sub : nbr G B x ⊆ B.erase c := by
    intro i hi
    obtain ⟨ib,xi⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_erase.mpr ⟨?_,ib⟩
    intro e
    subst i
    exact Finset.disjoint_left.mp dis xr (Finset.mem_filter.mpr
      ⟨D.ra xr,(G.symm _ _).trans xi⟩)
  have width := S.width
  have count : (B.erase c).card = m-1 := by rw [Finset.card_erase_of_mem K.fb,S.bSize]
  have few := Finset.card_le_card sub
  refine ⟨by omega,?_⟩
  intro vx vf vg
  have ve := Finset.mem_erase.mpr (show v ≠ c ∧ v ∈ B from ⟨K.ne.symm,K.gb⟩)
  have miss : v ∉ nbr G B x := by
    intro hit
    exact (D.restrictTouch quiet xr (Finset.mem_filter.mp hit).2 K.gb vx K.fb
      ((G.symm _ _).trans K.fg)).elim vf vg
  have size := Finset.card_le_card (Finset.insert_subset ve sub)
  rw [Finset.card_insert_of_notMem miss] at size
  omega

#print axioms oneLink
#print axioms thinBound

end BFrame
end Formal384b.Anchored
