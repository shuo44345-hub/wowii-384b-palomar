module

public import H11CycleTestsDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}

theorem bitLe (G : Graph n) (x y : Fin n) : bit G x y ≤ 1 := by unfold bit; split <;> omega

theorem bitBy (G : Graph n) (x y : Fin n) (h : G.adj x y = true) : bit G x y = 1 :=
  if_pos h

theorem bitOff (G : Graph n) (x y : Fin n) (h : G.adj x y ≠ true) : bit G x y = 0 :=
  if_neg h

theorem pairEdges (G : Graph n) (a b : Fin n) (ab : a ≠ b) :
    edgeCount G {a,b} = bit G a b := by
  rw [edgeInsert G {b} a (by simp [ab])]
  have empty : edgeCount G {b} = 0 := by simp [edgeCount,oriented]
  rw [empty,Nat.zero_add]
  unfold degreeOn
  rw [Finset.card_filter]
  simp [bit]

theorem tripleEdges (G : Graph n) (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    edgeCount G {a,b,c} = bit G a b + bit G a c + bit G b c := by
  rw [edgeInsert G {b,c} a (by simp [ab,ac]),pairEdges G b c bc,
    degreeAdd G {c} b a (by simp [bc])]
  have single : degreeOn G {c} a = bit G a c := by
    unfold degreeOn
    rw [Finset.card_filter]
    simp [bit]
  rw [single,Nat.add_comm (bit G b c)]

theorem edgeBound (G : Graph n) (S : Finset (Fin n)) :
    2 * edgeCount G S ≤ S.card * (S.card-1) := by
  have row (x : Fin n) (hx : x ∈ S) : degreeOn G S x ≤ S.card-1 := by
    have sub : nbr G S x ⊆ S.erase x := by
      intro y hy
      obtain ⟨ys,e⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨(edgeNe G e).symm,ys⟩
    rw [← Finset.card_erase_of_mem hx]
    exact Finset.card_le_card sub
  have total := Finset.sum_le_sum row
  rw [twiceEdges,constantCount,Nat.mul_comm (S.card - 1)] at total
  exact total

def extra (G : Graph n) (x z : Fin n) (M : Finset (Fin n)) :=
  if G.adj x z = true then insert z M else M

theorem memExtra (G : Graph n) (x z t : Fin n) (M : Finset (Fin n)) :
    t ∈ extra G x z M ↔ (t = z ∧ G.adj x z = true) ∨ t ∈ M := by
  by_cases edge : G.adj x z = true <;> simp [extra,edge]

theorem sizeExtra (G : Graph n) (x z : Fin n) (M : Finset (Fin n)) (off : z ∉ M) :
    (extra G x z M).card = M.card + bit G x z := by
  by_cases edge : G.adj x z = true <;> simp [extra,edge,bit,Finset.card_insert_of_notMem off]

namespace Obstacle
variable (B : Obstacle G)

theorem wNeighbors (a b : Fin n) (au : a ∈ B.F.U) (bu : b ∈ B.F.U)
    (af : a ≠ B.f) (bf : b ≠ B.f) (ab : a ≠ b)
    (wa : G.adj B.w a = true) (wb : G.adj B.w b = true) :
    nbr G B.H B.w = {B.f,a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr B.fu),(G.symm _ _).trans B.R.wf⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr au),wa⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr bu),wb⟩
  · have cw : (nbr G B.H B.w).card = 3 := B.R.cubic
    simp [cw,ab,af.symm,bf.symm]

theorem wRank (a b : Fin n) (au : a ∈ B.F.U) (bu : b ∈ B.F.U)
    (af : a ≠ B.f) (bf : b ≠ B.f) (ab : a ≠ b)
    (wa : G.adj B.w a = true) (wb : G.adj B.w b = true) :
    G.trianglesAt B.w = bit G B.f a + bit G B.f b + bit G a b := by
  rw [B.rankIs B.w B.R.wu,B.wNeighbors a b au bu af bf ab wa wb,
    tripleEdges G B.f a b af.symm bf.symm ab]

theorem xNeighbors :
    nbr G B.H B.x = extra G B.x B.w (extra G B.x B.y (B.spots (B.mask B.x))) := by
  ext t
  rw [memExtra,memExtra,B.maskEdges]
  constructor
  · intro h
    obtain ⟨th,e⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_insert.mp th with ts | tu
    · subst t
      exact False.elim (B.R.xs e)
    rcases B.R.cover t tu with tf | tw | tx | ty | tr
    · subst t
      exact False.elim (B.R.xf e)
    · subst t
      exact Or.inl ⟨rfl,e⟩
    · subst t
      exact False.elim (edgeNe G e rfl)
    · subst t
      exact Or.inr (Or.inl ⟨rfl,e⟩)
    · exact Or.inr (Or.inr ⟨tr,e⟩)
  · rintro (⟨eq,e⟩ | ⟨eq,e⟩ | ⟨tr,e⟩)
    · subst t
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr B.R.wu),e⟩
    · subst t
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr B.R.yu),e⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr
        (Or.inr (Finset.mem_filter.mp (B.D.spokes tr)).1),e⟩

theorem yOff : B.y ∉ B.spots (B.mask B.x) := fun h => B.notRimY (B.spotRim _ h)

theorem wOff : B.w ∉ extra G B.x B.y (B.spots (B.mask B.x)) := by
  intro h
  rcases (memExtra _ _ _ _ _).mp h with h | h
  · exact B.yw h.1.symm
  · exact B.R.off (B.spotRim _ h)

theorem xDegree : degreeOn G B.H B.x = (B.mask B.x).card + bit G B.x B.y + bit G B.x B.w := by
  change (nbr G B.H B.x).card = _
  rw [B.xNeighbors,sizeExtra _ _ _ _ B.wOff,sizeExtra _ _ _ _ B.yOff,B.spotSize]

theorem yDegree : degreeOn G B.H B.y = (B.mask B.y).card + bit G B.x B.y + bit G B.y B.w := by
  rw [bitRev G B.x B.y]
  exact B.flip.xDegree

theorem xBaseEdges :
    edgeCount G (extra G B.x B.y (B.spots (B.mask B.x))) =
    edgeCount G (B.spots (B.mask B.x)) +
      (if G.adj B.x B.y = true then (B.mask B.x ∩ B.mask B.y).card else 0) := by
  unfold extra
  split
  · rw [edgeInsert _ _ _ B.yOff,B.degreeSpots,Finset.inter_comm]
  · simp

theorem xRank (off : G.adj B.x B.w ≠ true) :
    G.trianglesAt B.x = edgeCount G (B.spots (B.mask B.x)) +
      (if G.adj B.x B.y = true then (B.mask B.x ∩ B.mask B.y).card else 0) := by
  rw [B.rankIs B.x B.R.xu,B.xNeighbors,← B.xBaseEdges]
  simp only [extra,if_neg off]

theorem pairedDegrees (xw : G.adj B.x B.w ≠ true) (yw : G.adj B.y B.w ≠ true) :
    3 ≤ (B.mask B.x).card + bit G B.x B.y ∧ 3 ≤ (B.mask B.y).card + bit G B.x B.y ∧
    7 ≤ (B.mask B.x).card + (B.mask B.y).card + 2 * bit G B.x B.y := by
  have dx := B.xDegree
  have dy := B.yDegree
  rw [bitOff _ _ _ xw] at dx
  rw [bitOff _ _ _ yw] at dy
  have lx : 3 ≤ degreeOn G B.H B.x := internalFloor B.A B.x B.R.xu
  have ly : 3 ≤ degreeOn G B.H B.y := internalFloor B.A B.y B.R.yu
  have cw : degreeOn G B.H B.w = 3 := B.R.cubic
  have all := B.threeRows B.x B.y B.w B.R.xu B.R.yu B.R.wu B.R.xy B.xw B.yw
  omega

#print axioms wRank
#print axioms xRank
#print axioms pairedDegrees
end Obstacle
end Formal384b.H11SinglePendant.Cycle
