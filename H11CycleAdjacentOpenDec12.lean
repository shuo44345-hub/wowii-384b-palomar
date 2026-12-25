module

public import H11CycleGapDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}

namespace Obstacle
variable (B : Obstacle G)

structure Exposed (B : Obstacle G) : Prop where
  d : B.Double 1
  off : G.adj B.x B.y ≠ true
  hole : B.Hole 3
  no0 : G.adj (B.v 3) (B.v 0) ≠ true
  no1 : G.adj (B.v 3) (B.v 1) ≠ true

theorem expose (D : B.Double 1) (off : G.adj B.x B.y ≠ true) :
    ∃ C : Obstacle G, C.Exposed := by
  have cap := (B.independentGap D off).2
  obtain ⟨t,tx,ty,far0,ts,t0⟩ := B.bareFromTriple 0 (Or.inl D.w0)
  obtain ⟨u,ux,uy,far1,_,u1⟩ := B.bareFromTriple 1 (Or.inl D.wi)
  have eq := Finset.card_le_one.mp cap t
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim tx ty⟩) u
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim ux uy⟩)
  subst u
  have choices := (show ∀ i : I, ¬ near i 0 → ¬ near i 1 → i = 3 ∨ i = 4 by decide) t far0 far1
  rcases choices with rfl | rfl
  · exact ⟨B,D,off,⟨fun h => (Finset.mem_union.mp h).elim tx ty,ts,by decide,by decide⟩,t0,u1⟩
  · let C := B.move 1 true
    have avoid : 3 ∉ C.mask C.x ∪ C.mask C.y := by
      intro h
      rcases Finset.mem_union.mp h with hx | hy
      · exact tx ((B.memMask B.x 4).mpr ((C.memMask C.x 3).mp hx))
      · exact ty ((B.memMask B.y 4).mpr ((C.memMask C.y 3).mp hy))
    exact ⟨C,⟨D.wi,D.w0,by decide⟩,off,⟨avoid,ts,by decide,by decide⟩,u1,t0⟩

theorem flipExposed (E : B.Exposed) : B.flip.Exposed := by
  have out : 3 ∉ B.flip.mask B.flip.x ∪ B.flip.mask B.flip.y := by
    intro h
    exact E.hole.out (Finset.mem_union.mpr (Finset.mem_union.mp h).symm)
  exact ⟨B.flipDouble E.d,fun e => E.off ((G.symm _ _).trans e),
    ⟨out,E.hole.hub,by decide,by decide⟩,E.no0,E.no1⟩

theorem sizes (E : B.Exposed) :
    ((B.mask B.x).card = 3 ∧ (B.mask B.y).card = 4) ∨
    ((B.mask B.y).card = 3 ∧ (B.mask B.x).card = 4) := by
  obtain ⟨xw,yw⟩ := B.doubleOff E.d
  obtain ⟨a,b,c⟩ := B.pairedDegrees xw yw
  rw [bitOff _ _ _ E.off] at a b c
  have over := B.pairedOverlap E.d
  have sub : B.mask B.x ∪ B.mask B.y ⊆ (Finset.univ : Mask).erase 3 := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun e => E.hole.out (e ▸ hi),Finset.mem_univ i⟩
  have upper := Finset.card_le_card sub
  rw [show ((Finset.univ : Mask).erase 3).card = 5 by decide] at upper
  have sum := Finset.card_union_add_card_inter (B.mask B.x) (B.mask B.y)
  omega

theorem mustChord (E : B.Exposed) (small : (B.mask B.x).card = 3) :
    G.adj (B.v 3) (B.v 5) = true := by
  have dx := B.xDegree
  rw [small,bitOff _ _ _ E.off,bitOff _ _ _ (B.doubleOff E.d).1] at dx
  have dw : degreeOn G B.H B.w = 3 := B.R.cubic
  have sum := B.threeRows B.x B.w (B.v 3) B.R.xu B.R.wu (B.D.inside 3)
    B.xw (B.vx 3).symm (B.vw 3).symm
  have dt := (B.holeInfo E.d 3 E.hole).1
  by_contra no
  have sub : B.mask (B.v 3) ⊆ ({2,4} : Mask) := by
    intro i hi
    have edge := (B.memMask _ _).mp hi
    exact (show ∀ j : I, j ≠ 0 → j ≠ 1 → j ≠ 3 → j ≠ 5 → j ∈ ({2,4} : Mask) by decide)
      i (fun e => E.no0 (e ▸ edge)) (fun e => E.no1 (e ▸ edge))
        (fun e => edgeNe G edge (congrArg B.v e.symm)) (fun e => no (e ▸ edge))
  have cap := (Finset.card_le_card sub).trans (show ({2,4} : Mask).card ≤ 2 by decide)
  omega

theorem oddExposed (M : Mask) (out : 3 ∉ M) : M ∩ sideMask 1 ⊆ ({1,5} : Mask) := by
  intro i hi
  obtain ⟨im,odd⟩ := Finset.mem_inter.mp hi
  exact (show ∀ j : I, j ∈ sideMask 1 → j ≠ 3 → j ∈ ({1,5} : Mask) by decide)
    i odd (fun e => out (e ▸ im))

theorem forcedLists (E : B.Exposed) (small : (B.mask B.x).card = 3)
    (large : (B.mask B.y).card = 4) :
    5 ∈ B.mask B.x ∧ 4 ∉ B.mask B.x ∧ B.mask B.y = ({0,2,4,5} : Mask) := by
  have n3x : 3 ∉ B.mask B.x := fun h => E.hole.out (Finset.mem_union.mpr (Or.inl h))
  have n3y : 3 ∉ B.mask B.y := fun h => E.hole.out (Finset.mem_union.mpr (Or.inr h))
  have ox := oddExposed _ n3x
  have oy := oddExposed _ n3y
  have ocard : ({1,5} : Mask).card = 2 := by decide
  have ycap := (Finset.card_le_card oy).trans ocard.le
  have sx := maskSplit (B.mask B.x)
  have sy := maskSplit (B.mask B.y)
  have p0 : (B.mask B.x ∩ sideMask 0).card ≤ 1 ∨ (B.mask B.y ∩ sideMask 0).card ≤ 1 :=
    B.pairedSide E.d 0
  have p1 : (B.mask B.x ∩ sideMask 1).card ≤ 1 ∨ (B.mask B.y ∩ sideMask 1).card ≤ 1 :=
    B.pairedSide E.d 1
  have xodd := Finset.eq_of_subset_of_card_le ox (by omega)
  have yeven : B.mask B.y ∩ sideMask 0 = sideMask 0 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
      have es : (sideMask 0).card = 3 := sideCard 0
      omega)
  have x1 : 1 ∈ B.mask B.x := (Finset.mem_inter.mp
    (show 1 ∈ B.mask B.x ∩ sideMask 1 by rw [xodd]; decide)).1
  have x5 : 5 ∈ B.mask B.x := (Finset.mem_inter.mp
    (show 5 ∈ B.mask B.x ∩ sideMask 1 by rw [xodd]; decide)).1
  have y4 : 4 ∈ B.mask B.y := (Finset.mem_inter.mp
    (show 4 ∈ B.mask B.y ∩ sideMask 0 by rw [yeven]; decide)).1
  obtain ⟨a,b⟩ := B.noCommonPair 1 4 E.d.wi diameter14 (by decide)
  have no1 : 1 ∉ B.mask B.y := fun h => b ⟨h,y4⟩
  refine ⟨x5,fun h => a ⟨x1,h⟩,?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    exact (show ∀ j : I, j ≠ 1 → j ≠ 3 → j ∈ ({0,2,4,5} : Mask) by decide)
      i (fun e => no1 (e ▸ hi)) (fun e => n3y (e ▸ hi))
  · rw [large]
    decide

theorem pair05 (D : B.Double 1) (chord : G.adj (B.v 3) (B.v 5) = true)
    (y0 : 0 ∈ B.mask B.y) (y5 : 5 ∈ B.mask B.y) : 2 ∉ B.mask B.x := by
  obtain ⟨t,d0,d5,tx,_,_,t5⟩ := B.bareFromPair 0 5 D.w0 (Or.inr ⟨by decide,y0,y5⟩)
  have choices := (show ∀ i : I, ¬ near i 0 → ¬ near i 5 → i = 2 ∨ i = 3 by decide) t d0 d5
  rcases choices with rfl | rfl
  · exact tx
  · exact False.elim (t5 chord)

theorem noExposed (E : B.Exposed) (small : (B.mask B.x).card = 3)
    (large : (B.mask B.y).card = 4) : False := by
  obtain ⟨x5,n4,eqy⟩ := B.forcedLists E small large
  have chord := B.mustChord E small
  have n2 := B.pair05 E.d chord (by rw [eqy]; decide) (by rw [eqy]; decide)
  have n3 : 3 ∉ B.mask B.x := fun h => E.hole.out (Finset.mem_union.mpr (Or.inl h))
  have x0 : 0 ∈ B.mask B.x := by
    by_contra n0
    have sub : B.mask B.x ⊆ ({1,5} : Mask) := by
      intro i hi
      exact (show ∀ j : I, j ≠ 0 → j ≠ 2 → j ≠ 3 → j ≠ 4 → j ∈ ({1,5} : Mask) by decide)
        i (fun e => n0 (e ▸ hi)) (fun e => n2 (e ▸ hi)) (fun e => n3 (e ▸ hi)) (fun e => n4 (e ▸ hi))
    have cap := (Finset.card_le_card sub).trans (show ({1,5} : Mask).card ≤ 2 by decide)
    omega
  have bad : 2 ∉ B.mask B.y := B.flip.pair05 (B.flipDouble E.d) chord x0 x5
  apply bad
  rw [eqy]
  decide

theorem noAdjacentOpen (D : B.Double 1) (off : G.adj B.x B.y ≠ true) : False := by
  obtain ⟨C,E⟩ := B.expose D off
  rcases C.sizes E with ⟨a,b⟩ | ⟨a,b⟩
  · exact C.noExposed E a b
  · exact C.flip.noExposed (C.flipExposed E) a b

#print axioms expose
#print axioms mustChord
#print axioms noAdjacentOpen
end Obstacle
end Formal384b.H11SinglePendant.Cycle
