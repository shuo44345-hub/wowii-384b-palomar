module

public import H11CycleGapDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}

namespace Obstacle
variable (B : Obstacle G)

theorem smallOwner (D : B.Double 1) (edge : G.adj B.x B.y = true)
    (M : Mask) (size : M.card = 3) (p : I) (k : Fin 2) (pm : p ∈ M)
    (fan : ∀ i ∈ M, i ≠ p → cyclic6 p i ∧ i ∈ sideMask k.val)
    (sub : B.mask B.x ⊆ M) (small : (B.mask B.x).card = 2) (full : B.mask B.y = M) : False := by
  have yside : M.erase p ⊆ B.mask B.y ∩ sideMask k.val := by
    intro i hi
    obtain ⟨ip,im⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_inter.mpr ⟨by rw [full]; exact im,(fan i im ip).2⟩
  have cap := Finset.card_le_card yside
  rw [Finset.card_erase_of_mem pm,size] at cap
  have low := (B.pairedSide D k).resolve_right (by omega)
  have xp : p ∈ B.mask B.x := by
    by_contra no
    have ax : B.mask B.x ⊆ B.mask B.x ∩ sideMask k.val := by
      intro i hi
      have ne : i ≠ p := fun eq => no (eq ▸ hi)
      exact Finset.mem_inter.mpr ⟨hi,(fan i (sub hi) ne).2⟩
    have bad := Finset.card_le_card ax
    omega
  have room : 0 < ((B.mask B.x).erase p).card := by
    rw [Finset.card_erase_of_mem xp,small]
    decide
  obtain ⟨j,hj⟩ := Finset.card_pos.mp room
  obtain ⟨jp,jx⟩ := Finset.mem_erase.mp hj
  have eq : B.mask B.x = {p,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact xp
      · exact jx
    · simp [small,jp.symm]
  have overlap : (B.mask B.x ∩ B.mask B.y).card = 2 := by
    rw [full,Finset.inter_eq_left.mpr sub,small]
  have rank := B.xRank (B.doubleOff D).1
  rw [if_pos edge,overlap,eq] at rank
  have pair : B.spots {p,j} = {B.v p,B.v j} := by simp [spots]
  have ne : B.v p ≠ B.v j := fun eq => jp (B.D.inj eq).symm
  rw [pair,pairEdges _ _ _ ne,bitBy _ _ _ (B.D.edge p j (fan j (sub jx) jp).1)] at rank
  exact B.ranksDiffer B.x B.w B.R.xu B.R.wu B.xw (rank.trans (B.adjacentRank D).symm)

theorem threeListBlocked (D : B.Double 1) (edge : G.adj B.x B.y = true)
    (M : Mask) (size : M.card = 3) (p : I) (k : Fin 2) (pm : p ∈ M)
    (fan : ∀ i ∈ M, i ≠ p → cyclic6 p i ∧ i ∈ sideMask k.val)
    (sub : B.mask B.x ∪ B.mask B.y ⊆ M) : False := by
  obtain ⟨xw,yw⟩ := B.doubleOff D
  have sum := (B.pairedDegrees xw yw).2.2
  rw [bitBy _ _ _ edge] at sum
  have overlap := B.pairedOverlap D
  have both := Finset.card_union_add_card_inter (B.mask B.x) (B.mask B.y)
  have cap := Finset.card_le_card sub
  have sx : B.mask B.x ⊆ M := fun _ h => sub (Finset.mem_union.mpr (Or.inl h))
  have sy : B.mask B.y ⊆ M := fun _ h => sub (Finset.mem_union.mpr (Or.inr h))
  have ax := Finset.card_le_card sx
  have byy := Finset.card_le_card sy
  by_cases small : (B.mask B.x).card = 2
  · exact B.smallOwner D edge M size p k pm fan sx small (Finset.eq_of_subset_of_card_le sy (by omega))
  · have eq : B.mask B.x = M := Finset.eq_of_subset_of_card_le sx (by omega)
    have two : (B.mask B.y).card = 2 := by omega
    exact B.flip.smallOwner (B.flipDouble D) ((G.symm _ _).trans edge) M size p k pm fan sy two eq

theorem adjacentCoverage (D : B.Double 1) (edge : G.adj B.x B.y = true) :
    3 ∉ B.mask B.x ∪ B.mask B.y ∧ 4 ∉ B.mask B.x ∪ B.mask B.y ∧
    2 ∈ B.mask B.x ∪ B.mask B.y ∧ 5 ∈ B.mask B.x ∪ B.mask B.y := by
  have no3 := B.oppositeAvoid 0 3 D.w0 diameter03 edge
  have no4 := B.oppositeAvoid 1 4 D.wi diameter14 edge
  refine ⟨no3,no4,?_,?_⟩
  · by_contra no2
    apply B.threeListBlocked D edge {0,1,5} (by decide) 0 1 (by decide) (by decide)
    intro i hi
    exact (show ∀ j : I, j ≠ 2 → j ≠ 3 → j ≠ 4 → j ∈ ({0,1,5} : Mask) by decide)
      i (fun eq => no2 (eq ▸ hi)) (fun eq => no3 (eq ▸ hi)) (fun eq => no4 (eq ▸ hi))
  · by_contra no5
    apply B.threeListBlocked D edge {0,1,2} (by decide) 1 0 (by decide) (by decide)
    intro i hi
    exact (show ∀ j : I, j ≠ 3 → j ≠ 4 → j ≠ 5 → j ∈ ({0,1,2} : Mask) by decide)
      i (fun eq => no3 (eq ▸ hi)) (fun eq => no4 (eq ▸ hi)) (fun eq => no5 (eq ▸ hi))

theorem adjacentHoleRanks (D : B.Double 1) (edge : G.adj B.x B.y = true) :
    (G.trianglesAt (B.v 3) = 2 ∨ G.trianglesAt (B.v 3) = 4) ∧
    (G.trianglesAt (B.v 4) = 2 ∨ G.trianglesAt (B.v 4) = 4) := by
  obtain ⟨no3,no4,in2,in5⟩ := B.adjacentCoverage D edge
  obtain ⟨u,u0,u2,us,h0,h2⟩ := B.unionPair 0 2 D.w0 edge in2
  obtain ⟨t,t1,t5,ts,h1,h5⟩ := B.unionPair 1 5 D.wi edge in5
  have eq4 := (show ∀ j : I, ¬ near j 0 → ¬ near j 2 → j = 4 by decide) u u0 u2
  have eq3 := (show ∀ j : I, ¬ near j 1 → ¬ near j 5 → j = 3 by decide) t t1 t5
  subst u
  subst t
  have m3 : B.mask (B.v 3) ⊆ ({0,2,4} : Mask) := by
    intro i hi
    have e := (B.memMask _ _).mp hi
    exact (show ∀ j : I, j ≠ 1 → j ≠ 3 → j ≠ 5 → j ∈ ({0,2,4} : Mask) by decide)
      i (fun eq => h1 (eq ▸ e)) (fun eq => edgeNe G e (congrArg B.v eq.symm)) (fun eq => h5 (eq ▸ e))
  have m4 : B.mask (B.v 4) ⊆ ({1,3,5} : Mask) := by
    intro i hi
    have e := (B.memMask _ _).mp hi
    exact (show ∀ j : I, j ≠ 0 → j ≠ 2 → j ≠ 4 → j ∈ ({1,3,5} : Mask) by decide)
      i (fun eq => h0 (eq ▸ e)) (fun eq => h2 (eq ▸ e)) (fun eq => edgeNe G e (congrArg B.v eq.symm))
  constructor
  · apply B.holeSmallRank D 3 4 ⟨no3,ts,by decide,by decide⟩ (by decide)
      ((Finset.card_le_card m3).trans Finset.card_le_three)
    intro i hi e
    have ij := m3 hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at ij
    rcases ij with rfl | rfl | rfl
    · exact h0 e
    · exact h2 e
    · exact edgeNe G e rfl
  · apply B.holeSmallRank D 4 3 ⟨no4,us,by decide,by decide⟩ (by decide)
      ((Finset.card_le_card m4).trans Finset.card_le_three)
    intro i hi e
    have ij := m4 hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at ij
    rcases ij with rfl | rfl | rfl
    · exact h1 e
    · exact edgeNe G e rfl
    · exact h5 e

theorem adjacentOwnerLarge (D : B.Double 1) (edge : G.adj B.x B.y = true) :
    5 ≤ G.trianglesAt B.x ∧ 3 ≤ (B.mask B.x).card := by
  obtain ⟨r3,r4⟩ := B.adjacentHoleRanks D edge
  have ne34 := B.ranksDiffer (B.v 3) (B.v 4) (B.D.inside 3) (B.D.inside 4)
    (fun h => (show (3 : I) ≠ 4 by decide) (B.D.inj h))
  have rw3 := B.adjacentRank D
  have n3 := B.ranksDiffer B.x (B.v 3) B.R.xu (B.D.inside 3) (B.vx 3).symm
  have n4 := B.ranksDiffer B.x (B.v 4) B.R.xu (B.D.inside 4) (B.vx 4).symm
  have nw := B.ranksDiffer B.x B.w B.R.xu B.R.wu B.xw
  have floorX := B.rankFloor B.x B.R.xu
  have high : 5 ≤ G.trianglesAt B.x := by omega
  refine ⟨high,?_⟩
  by_contra small
  have deg := B.xDegree
  rw [bitBy _ _ _ edge,bitOff _ _ _ (B.doubleOff D).1] at deg
  have cap := Nat.mul_le_mul (show degreeOn G B.H B.x ≤ 3 by omega)
    (show degreeOn G B.H B.x - 1 ≤ 2 by omega)
  have prod : 2 * G.trianglesAt B.x ≤ degreeOn G B.H B.x * (degreeOn G B.H B.x - 1) :=
    (rankFacts B.A).2.2 _ B.R.xu
  omega

theorem adjacentOwnerFive (D : B.Double 1) (edge : G.adj B.x B.y = true) :
    G.trianglesAt B.x = 5 := by
  obtain ⟨high,lx⟩ := B.adjacentOwnerLarge D edge
  have ly : 3 ≤ (B.mask B.y).card := (B.flip.adjacentOwnerLarge
    (B.flipDouble D) ((G.symm _ _).trans edge)).2
  obtain ⟨n3,n4,_⟩ := B.adjacentCoverage D edge
  have sub : B.mask B.x ∪ B.mask B.y ⊆ ({0,1,2,5} : Mask) := by
    intro i hi
    exact (show ∀ j : I, j ≠ 3 → j ≠ 4 → j ∈ ({0,1,2,5} : Mask) by decide)
      i (fun eq => n3 (eq ▸ hi)) (fun eq => n4 (eq ▸ hi))
  have cap := (Finset.card_le_card sub).trans (show ({0,1,2,5} : Mask).card ≤ 4 by decide)
  have overlap := B.pairedOverlap D
  have sum := Finset.card_union_add_card_inter (B.mask B.x) (B.mask B.y)
  have size : (B.mask B.x).card = 3 := by omega
  have up := edgeBound G (B.spots (B.mask B.x))
  rw [B.spotSize,size] at up
  have eq := B.xRank (B.doubleOff D).1
  rw [if_pos edge] at eq
  omega

theorem noAdjacentEdge (D : B.Double 1) (edge : G.adj B.x B.y = true) : False := by
  have rx := B.adjacentOwnerFive D edge
  have ry : G.trianglesAt B.y = 5 :=
    B.flip.adjacentOwnerFive (B.flipDouble D) ((G.symm _ _).trans edge)
  exact B.ranksDiffer B.x B.y B.R.xu B.R.yu B.R.xy (rx.trans ry.symm)

#print axioms noAdjacentEdge
end Obstacle
end Formal384b.H11SinglePendant.Cycle
