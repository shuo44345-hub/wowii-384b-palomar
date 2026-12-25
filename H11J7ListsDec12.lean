module

public import H11SevenFrameDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven.Counter
open H11Rank Cycle
variable {n : Nat} {G : Graph n} (B : Counter G)

theorem xNeigh : nbr G B.H B.x = extra G B.x B.y B.X := by
  ext t
  rw [memExtra]
  constructor
  · intro h
    obtain ⟨th,e⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_insert.mp th with ts | tu
    · subst t
      exact False.elim (B.xs e)
    rcases B.cover t tu with tf | tx | ty | tj
    · subst t
      exact False.elim (B.mx e)
    · subst t
      exact False.elim (edgeNe G e rfl)
    · subst t
      exact Or.inl ⟨rfl,e⟩
    · exact Or.inr (Finset.mem_filter.mpr ⟨tj,e⟩)
  · rintro (⟨rfl,e⟩ | h)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr B.yu),e⟩
    · obtain ⟨tj,e⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr (B.ju tj)),e⟩

theorem degreeX : degreeOn G B.H B.x = B.X.card + bit G B.x B.y := by
  change (nbr G B.H B.x).card = _
  rw [B.xNeigh,sizeExtra _ _ _ _ (fun h => B.outY (B.nj _ h))]

theorem degreeY : degreeOn G B.H B.y = B.Y.card + bit G B.x B.y := by
  rw [bitRev G B.x B.y]
  exact B.flip.degreeX

theorem rankX : G.trianglesAt B.x =
    edgeCount G B.X + (if G.adj B.x B.y = true then (B.X ∩ B.Y).card else 0) := by
  rw [B.rank B.x B.xu,B.xNeigh]
  by_cases e : G.adj B.x B.y = true
  · have eq : nbr G B.X B.y = B.X ∩ B.Y := by
      ext t
      constructor
      · intro h
        obtain ⟨tx,yt⟩ := Finset.mem_filter.mp h
        exact Finset.mem_inter.mpr ⟨tx,Finset.mem_filter.mpr ⟨B.nj _ tx,yt⟩⟩
      · intro h
        obtain ⟨tx,ty⟩ := Finset.mem_inter.mp h
        exact Finset.mem_filter.mpr ⟨tx,(Finset.mem_filter.mp ty).2⟩
    rw [extra,if_pos e,if_pos e,edgeInsert G B.X B.y (fun h => B.outY (B.nj _ h)),← eq] <;> rfl
  · simp [extra,e]

theorem rankY : G.trianglesAt B.y =
    edgeCount G B.Y + (if G.adj B.x B.y = true then (B.X ∩ B.Y).card else 0) := by
  rw [G.symm B.x B.y,Finset.inter_comm B.X B.Y]
  exact B.flip.rankX

theorem edgesNe : edgeCount G B.X ≠ edgeCount G B.Y := by
  intro eq
  apply B.diff _ _ B.xu B.yu B.xy
  rw [B.rankX,B.rankY,eq]

theorem listsNe : B.X ≠ B.Y := fun eq => B.edgesNe (congrArg (edgeCount G) eq)

theorem sizes : 2 ≤ B.X.card ∧ 2 ≤ B.Y.card ∧ 3 ≤ B.M.card := by
  have hx : 3 ≤ degreeOn G B.H B.x := internalFloor B.A _ B.xu
  have hy : 3 ≤ degreeOn G B.H B.y := internalFloor B.A _ B.yu
  rw [B.degreeX] at hx
  rw [B.degreeY] at hy
  have cap := bitLe G B.x B.y
  refine ⟨by omega,by omega,?_⟩
  by_contra small
  have l : B.X ⊆ B.M := Finset.subset_union_left
  have r : B.Y ⊆ B.M := Finset.subset_union_right
  exact B.listsNe ((Finset.eq_of_subset_of_card_le l (by omega)).trans
    (Finset.eq_of_subset_of_card_le r (by omega)).symm)

theorem rNeigh (t : Fin n) (tr : t ∈ B.R) :
    nbr G B.H t = insert B.f (B.N t) := by
  ext z
  constructor
  · intro h
    obtain ⟨zh,e⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_insert.mp zh with zs | zu
    · subst z
      exact False.elim (B.rs t tr e)
    rcases B.cover z zu with zf | zx | zy | zj
    · exact Finset.mem_insert.mpr (Or.inl zf)
    · subst z
      exact False.elim (B.rm t tr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨B.rj tr,(G.symm _ _).trans e⟩))))
    · subst z
      exact False.elim (B.rm t tr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨B.rj tr,(G.symm _ _).trans e⟩))))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨zj,e⟩))
  · intro h
    rcases Finset.mem_insert.mp h with eq | n
    · subst z
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr B.fu),B.hitF _ (B.rj tr)⟩
    · obtain ⟨zj,e⟩ := Finset.mem_filter.mp n
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr (B.ju zj)),e⟩

theorem degreeR (t : Fin n) (tr : t ∈ B.R) : degreeOn G B.H t = (B.N t).card + 1 := by
  change (nbr G B.H t).card = _
  rw [B.rNeigh t tr,Finset.card_insert_of_notMem (fun h => B.outF (B.nj _ h))]

theorem twoR (t : Fin n) (tr : t ∈ B.R) : 2 ≤ (B.N t).card := by
  have d : 3 ≤ degreeOn G B.H t := internalFloor B.A _ (B.ju (B.rj tr))
  rw [B.degreeR t tr] at d
  omega

theorem rankR (t : Fin n) (tr : t ∈ B.R) :
    G.trianglesAt t = edgeCount G (B.N t) + (B.N t).card := by
  have allN : nbr G (B.N t) B.f = B.N t := by
    ext z
    exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h =>
      Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp (B.nj _ h)).2⟩⟩
  rw [B.rank t (B.ju (B.rj tr)),B.rNeigh t tr,edgeInsert G _ B.f (fun h => B.outF (B.nj _ h))]
  change _ + (nbr G (B.N t) B.f).card = _
  rw [allN]

#print axioms rankX
#print axioms sizes
#print axioms rankR
end Formal384b.H11SinglePendant.Seven.Counter
