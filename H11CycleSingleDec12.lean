module

public import H11CycleShapeDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}

theorem atMostOneEdge (G : Graph n) (S : Finset (Fin n)) (small : S.card ≤ 2) :
    edgeCount G S ≤ 1 := by
  have hi := Nat.mul_le_mul small (show S.card-1 ≤ 1 by omega)
  have lo := edgeBound G S
  omega

namespace Obstacle
variable (B : Obstacle G)

theorem bareTwo (wx : G.adj B.w B.x = true) : (B.mask B.x ∪ B.mask B.y).card ≤ 4 := by
  let M := B.mask B.x ∪ B.mask B.y
  have existsMiss (i : I) : ∃ t ∈ (Finset.univ \ M), t ≠ i := by
    obtain ⟨t,tx,ty,far,_⟩ := B.bareFromTriple i (Or.inr (Or.inl wx))
    exact ⟨t,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim tx ty⟩,
      fun eq => far (Or.inl eq)⟩
  obtain ⟨i,hi,_⟩ := existsMiss 0
  obtain ⟨j,hj,ji⟩ := existsMiss i
  have two : 1 < (Finset.univ \ M).card := Finset.one_lt_card.mpr ⟨j,hj,i,hi,ji⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at two
  change M.card ≤ 4
  omega

theorem singleRank (D : B.Single) :
    G.trianglesAt B.w = 2 ∧ 0 ∈ B.mask B.x ∧ G.adj B.y B.w ≠ true := by
  have rw0 := B.wRank _ _ (B.D.inside 0) B.R.xu (B.vf 0) B.R.xnf (B.vx 0) D.w0 D.wx
  rw [bitBy _ _ _ (B.D.spoke 0),bitRev G B.f B.x,bitOff _ _ _ B.R.xf,
    bitRev G (B.v 0) B.x] at rw0
  have lb := B.rankFloor B.w B.R.wu
  have x0 : G.adj B.x (B.v 0) = true := by
    by_contra no
    rw [bitOff _ _ _ no] at rw0
    omega
  rw [bitBy _ _ _ x0] at rw0
  refine ⟨by omega,(B.memMask _ _).mpr x0,?_⟩
  intro e
  have yn : B.y ∈ nbr G B.H B.w := Finset.mem_filter.mpr
    ⟨Finset.mem_insert.mpr (Or.inr B.R.yu),(G.symm _ _).trans e⟩
  rw [B.wNeighbors _ _ (B.D.inside 0) B.R.xu (B.vf 0) B.R.xnf (B.vx 0) D.w0 D.wx] at yn
  simp only [Finset.mem_insert,Finset.mem_singleton] at yn
  exact yn.elim B.R.ynf (fun h => h.elim (B.vy 0).symm B.R.xy.symm)

theorem singleParity (D : B.Single) :
    (B.mask B.y ∩ sideMask 1).card ≥ 2 ∧ (B.mask B.x ∩ sideMask 1).card = 0 ∧
      (if G.adj B.x B.y = true then (B.mask B.x ∩ B.mask B.y).card else 0) = 0 := by
  obtain ⟨_,_,yw⟩ := B.singleRank D
  have xw := (G.symm _ _).trans D.wx
  have even : 0 ∈ B.mask B.w ∩ sideMask 0 :=
    Finset.mem_inter.mpr ⟨(B.memMask _ _).mpr D.w0,by decide⟩
  have pos := Finset.card_pos.mpr ⟨0,even⟩
  have low : (B.mask B.y ∩ sideMask 0).card + bit G B.y B.x ≤ 1 :=
    B.keepX 0 (by rw [bitBy _ _ _ D.wx]; change 2 ≤ (B.mask B.w ∩ sideMask 0).card + 1; omega)
  rw [bitRev G B.y B.x] at low
  have dy := B.yDegree
  rw [bitOff _ _ _ yw] at dy
  have ly : 3 ≤ degreeOn G B.H B.y := internalFloor B.A B.y B.R.yu
  have size := maskSplit (B.mask B.y)
  have oddY : 2 ≤ (B.mask B.y ∩ sideMask 1).card := by omega
  have fail : (B.mask B.x ∩ sideMask 1).card + bit G B.x B.w ≤ 1 ∨
      (B.mask B.y ∩ sideMask 1).card + bit G B.y B.w ≤ 1 := B.keepW 1
  rw [bitBy _ _ _ xw,bitOff _ _ _ yw] at fail
  have oddX : (B.mask B.x ∩ sideMask 1).card = 0 := by omega
  refine ⟨oddY,oddX,?_⟩
  split
  · rename_i xy
    rw [bitBy _ _ _ xy] at low
    rw [← maskSplit]
    have cap0 : ((B.mask B.x ∩ B.mask B.y) ∩ sideMask 0).card ≤
        (B.mask B.y ∩ sideMask 0).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨h,p⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).2,p⟩
    have cap1 : ((B.mask B.x ∩ B.mask B.y) ∩ sideMask 1).card ≤
        (B.mask B.x ∩ sideMask 1).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨h,p⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,p⟩
    omega
  · rfl

theorem noSingle (D : B.Single) : False := by
  obtain ⟨rw0,_,yw⟩ := B.singleRank D
  obtain ⟨oddY,oddX,bonus⟩ := B.singleParity D
  let M := extra G B.x B.y (B.spots (B.mask B.x))
  have wM : degreeOn G M B.w ≤ 1 := by
    have sub : nbr G M B.w ⊆ ({B.v 0} : Finset (Fin n)) := by
      intro t ht
      obtain ⟨tm,wt⟩ := Finset.mem_filter.mp ht
      rcases (memExtra _ _ _ _ _).mp tm with pair | rim
      · have h := pair.1
        subst t
        exact False.elim (yw ((G.symm _ _).trans wt))
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rim
      have neigh : B.v i ∈ nbr G B.H B.w := Finset.mem_filter.mpr
        ⟨Finset.mem_insert.mpr (Or.inr (B.D.inside i)),wt⟩
      rw [B.wNeighbors _ _ (B.D.inside 0) B.R.xu (B.vf 0) B.R.xnf (B.vx 0) D.w0 D.wx] at neigh
      simp only [Finset.mem_insert,Finset.mem_singleton] at neigh
      exact Finset.mem_singleton.mpr ((neigh.resolve_left (B.vf i)).resolve_right (B.vx i))
    exact (Finset.card_le_card sub).trans (by simp)
  have xw := (G.symm _ _).trans D.wx
  have row := B.rankIs B.x B.R.xu
  rw [B.xNeighbors] at row
  have eq : extra G B.x B.w M = insert B.w M := if_pos xw
  rw [eq,edgeInsert G M B.w B.wOff] at row
  have base : edgeCount G M = edgeCount G (B.spots (B.mask B.x)) := by
    unfold M
    rw [B.xBaseEdges,bonus,Nat.add_zero]
  rw [base] at row
  have lx := B.rankFloor B.x B.R.xu
  have different := B.ranksDiffer B.x B.w B.R.xu B.R.wu B.xw
  have lower : 3 ≤ (B.mask B.x).card := by
    by_contra h
    have upper := atMostOneEdge G (B.spots (B.mask B.x)) (by rw [B.spotSize]; omega)
    omega
  have sub : B.mask B.x ∪ (B.mask B.y ∩ sideMask 1) ⊆ B.mask B.x ∪ B.mask B.y :=
    Finset.union_subset_union (fun _ h => h) (fun _ h => (Finset.mem_inter.mp h).1)
  have tight := (Finset.card_le_card sub).trans (B.bareTwo D.wx)
  have dj : Disjoint (B.mask B.x) (B.mask B.y ∩ sideMask 1) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have bad : i ∈ B.mask B.x ∩ sideMask 1 :=
      Finset.mem_inter.mpr ⟨hi,(Finset.mem_inter.mp hj).2⟩
    rw [Finset.card_eq_zero.mp oddX] at bad
    exact Finset.notMem_empty _ bad
  rw [Finset.card_union_of_disjoint dj] at tight
  omega

#print axioms noSingle
end Obstacle
end Formal384b.H11SinglePendant.Cycle
