module

public import H11CycleDiameterDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}

theorem isolatedBound (G : Graph n) (M : Finset (Fin n)) (t : Fin n) (mem : t ∈ M)
    (isolated : ∀ y ∈ M, G.adj t y ≠ true) (small : M.card ≤ 3) :
    edgeCount G M ≤ 1 := by
  have sz : (M.erase t).card ≤ 2 := by rw [Finset.card_erase_of_mem mem]; omega
  have sum := edgeInsert G (M.erase t) t (Finset.notMem_erase _ _)
  rw [Finset.insert_erase mem] at sum
  have zero : degreeOn G (M.erase t) t = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨xe,edge⟩ := Finset.mem_filter.mp hx
    exact isolated x (Finset.mem_erase.mp xe).2 edge
  rw [sum,zero,Nat.add_zero]
  exact atMostOneEdge G _ sz

namespace Obstacle
variable (B : Obstacle G)

structure Hole (B : Obstacle G) (t : I) : Prop where
  out : t ∉ B.mask B.x ∪ B.mask B.y
  hub : G.adj (B.v t) B.s ≠ true
  ne0 : t ≠ 0
  ne1 : t ≠ 1

theorem adjacentRank (D : B.Double 1) : G.trianglesAt B.w = 3 := by
  rw [B.doubleRank D,bitBy _ _ _ (B.D.edge 0 1 (by decide))]

theorem holeNeighbors (D : B.Double 1) (t : I) (h : B.Hole t) :
    nbr G B.H (B.v t) = insert B.f (B.spots (B.mask (B.v t))) := by
  have wn := B.wNeighbors _ _ (B.D.inside 0) (B.D.inside 1) (B.vf 0) (B.vf 1)
    (fun e => D.ne (B.D.inj e)) D.w0 D.wi
  ext y
  constructor
  · intro hy
    obtain ⟨yh,e⟩ := Finset.mem_filter.mp hy
    rcases Finset.mem_insert.mp yh with ys | yu
    · subst y
      exact False.elim (h.hub e)
    rcases B.R.cover y yu with yf | yw | yx | yy | yr
    · exact Finset.mem_insert.mpr (Or.inl yf)
    · subst y
      have tw : B.v t ∈ nbr G B.H B.w := Finset.mem_filter.mpr
        ⟨Finset.mem_insert.mpr (Or.inr (B.D.inside t)),(G.symm _ _).trans e⟩
      rw [wn] at tw
      simp only [Finset.mem_insert,Finset.mem_singleton] at tw
      rcases tw with eq | eq | eq
      · exact False.elim (B.vf t eq)
      · exact False.elim (h.ne0 (B.D.inj eq))
      · exact False.elim (h.ne1 (B.D.inj eq))
    · subst y
      exact False.elim (h.out (Finset.mem_union.mpr
        (Or.inl ((B.memMask _ _).mpr ((G.symm _ _).trans e)))))
    · subst y
      exact False.elim (h.out (Finset.mem_union.mpr
        (Or.inr ((B.memMask _ _).mpr ((G.symm _ _).trans e)))))
    · exact Finset.mem_insert.mpr (Or.inr ((B.maskEdges _ _).mpr ⟨yr,e⟩))
  · intro hy
    rcases Finset.mem_insert.mp hy with eq | spot
    · subst y
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr B.fu),(G.symm _ _).trans (B.D.spoke t)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr (B.spotIn _ spot)),
        ((B.maskEdges _ _).mp spot).2⟩

theorem holeInfo (D : B.Double 1) (t : I) (h : B.Hole t) :
    degreeOn G B.H (B.v t) = (B.mask (B.v t)).card + 1 ∧
    G.trianglesAt (B.v t) =
      edgeCount G (B.spots (B.mask (B.v t))) + (B.mask (B.v t)).card := by
  let M := B.mask (B.v t)
  have off : B.f ∉ B.spots M := by
    intro he
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp he
    exact B.vf i eq
  have all : B.mask B.f = Finset.univ := by
    ext i
    exact ⟨fun _ => Finset.mem_univ _,fun _ => (B.memMask _ _).mpr (B.D.spoke i)⟩
  constructor
  · change (nbr G B.H (B.v t)).card = _
    rw [B.holeNeighbors D t h,Finset.card_insert_of_notMem off,B.spotSize]
  · rw [B.rankIs _ (B.D.inside t),B.holeNeighbors D t h,edgeInsert G _ B.f off,
        B.degreeSpots,all,Finset.univ_inter]

theorem holeSmallRank (D : B.Double 1) (t u : I) (h : B.Hole t) (tu : cyclic6 t u)
    (small : (B.mask (B.v t)).card ≤ 3)
    (alone : ∀ j ∈ B.mask (B.v t), G.adj (B.v u) (B.v j) ≠ true) :
    G.trianglesAt (B.v t) = 2 ∨ G.trianglesAt (B.v t) = 4 := by
  have mem : B.v u ∈ B.spots (B.mask (B.v t)) :=
    (B.memSpots _ _).mpr ((B.memMask _ _).mpr (B.D.edge t u tu))
  have cap := isolatedBound G _ _ mem (by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact alone j hj) (by rw [B.spotSize]; exact small)
  have eq := (B.holeInfo D t h).2
  have low := B.rankFloor _ (B.D.inside t)
  have ne := B.ranksDiffer _ _ (B.D.inside t) B.R.wu (B.vw t)
  have cw := B.adjacentRank D
  change G.trianglesAt (B.v t) ≠ G.trianglesAt B.w at ne
  change 2 ≤ G.trianglesAt (B.v t) at low
  omega

theorem flipDouble {i : I} (d : B.Double i) : B.flip.Double i := ⟨d.w0,d.wi,d.ne⟩

theorem unionPair (i j : I) (wi : G.adj B.w (B.v i) = true)
    (edge : G.adj B.x B.y = true) (inU : j ∈ B.mask B.x ∪ B.mask B.y) :
    ∃ t : I, ¬ near t i ∧ ¬ near t j ∧ G.adj (B.v t) B.s ≠ true ∧
      G.adj (B.v t) (B.v i) ≠ true ∧ G.adj (B.v t) (B.v j) ≠ true := by
  rcases Finset.mem_union.mp inU with xj | yj
  · obtain ⟨t,di,dj,_,rest⟩ := B.flip.bareFromPair i j wi (Or.inl ⟨(G.symm _ _).trans edge,xj⟩)
    exact ⟨t,di,dj,rest⟩
  · obtain ⟨t,di,dj,_,rest⟩ := B.bareFromPair i j wi (Or.inl ⟨edge,yj⟩)
    exact ⟨t,di,dj,rest⟩

#print axioms holeInfo
#print axioms holeSmallRank
end Obstacle
end Formal384b.H11SinglePendant.Cycle
