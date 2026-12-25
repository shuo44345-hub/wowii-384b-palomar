module

public import H11CycleRankDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}

theorem maskSplit (M : Mask) :
    (M ∩ sideMask 0).card + (M ∩ sideMask 1).card = M.card := by
  have dj : Disjoint (M ∩ sideMask 0) (M ∩ sideMask 1) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have a := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    have b := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    omega
  have eq : (M ∩ sideMask 0) ∪ (M ∩ sideMask 1) = M := by
    ext i
    simp only [sideMask,Finset.mem_union,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : i ∈ M
    · simp only [h,true_and,iff_true]
      omega
    · simp [h]
  rw [← Finset.card_union_of_disjoint dj,eq]

namespace Obstacle
variable (B : Obstacle G)

structure Single (B : Obstacle G) : Prop where
  w0 : G.adj B.w (B.v 0) = true
  wx : G.adj B.w B.x = true

structure Double (B : Obstacle G) (i : I) : Prop where
  w0 : G.adj B.w (B.v 0) = true
  wi : G.adj B.w (B.v i) = true
  ne : (0 : I) ≠ i

def Normal (B : Obstacle G) : Prop := B.Single ∨ B.Double 1 ∨ B.Double 2 ∨ B.Double 3

theorem withFirst (B : Obstacle G) (a b : Fin n) (au : a ∈ B.F.U) (bu : b ∈ B.F.U)
    (af : a ≠ B.f) (bf : b ≠ B.f) (ab : a ≠ b)
    (wa : G.adj B.w a = true) (wb : G.adj B.w b = true) (fa : G.adj B.f a = true) :
    ∃ C : Obstacle G, C.Normal := by
  have ar : a ∈ B.D.rim := by
    rcases B.R.cover a au with h | h | h | h | h
    · exact False.elim (af h)
    · subst a
      exact False.elim (edgeNe G wa rfl)
    · subst a
      exact False.elim (B.R.xf ((G.symm _ _).trans fa))
    · subst a
      exact False.elim (B.R.yf ((G.symm _ _).trans fa))
    · exact h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ar
  rcases B.R.cover b bu with h | h | h | h | h
  · exact False.elim (bf h)
  · subst b
    exact False.elim (edgeNe G wb rfl)
  · subst b
    refine ⟨B.move i false,Or.inl ⟨?_,wb⟩⟩
    change G.adj B.w (B.v (turn i false 0)) = true
    rw [turnOrigin]
    exact wa
  · subst b
    refine ⟨B.flip.move i false,Or.inl ⟨?_,wb⟩⟩
    change G.adj B.w (B.v (turn i false 0)) = true
    rw [turnOrigin]
    exact wa
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    have ij : i ≠ j := fun h => ab (congrArg B.v h)
    obtain ⟨rev,choice⟩ := turnOther i j ij
    have zero : G.adj (B.move i rev).w ((B.move i rev).v 0) = true := by
      change G.adj B.w (B.v (turn i rev 0)) = true
      rw [turnOrigin]
      exact wa
    have other (k : I) (hk : turn i rev k = j) : G.adj (B.move i rev).w ((B.move i rev).v k) = true := by
      change G.adj B.w (B.v (turn i rev k)) = true
      rw [hk]
      exact wb
    refine ⟨B.move i rev,Or.inr ?_⟩
    rcases choice with h1 | h2 | h3
    · exact Or.inl ⟨zero,other 1 h1,by decide⟩
    · exact Or.inr (Or.inl ⟨zero,other 2 h2,by decide⟩)
    · exact Or.inr (Or.inr ⟨zero,other 3 h3,by decide⟩)

theorem normalize (B : Obstacle G) : ∃ C : Obstacle G, C.Normal := by
  let N := nbr G B.H B.w
  have fw : B.f ∈ N := Finset.mem_filter.mpr
    ⟨Finset.mem_insert.mpr (Or.inr B.fu),(G.symm _ _).trans B.R.wf⟩
  have three : N.card = 3 := B.R.cubic
  have room : 1 < (N.erase B.f).card := by rw [Finset.card_erase_of_mem fw,three]; decide
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp room
  have data (t : Fin n) (ht : t ∈ N.erase B.f) : t ≠ B.f ∧ t ∈ B.F.U ∧ G.adj B.w t = true := by
    obtain ⟨tf,tn⟩ := Finset.mem_erase.mp ht
    obtain ⟨th,edge⟩ := Finset.mem_filter.mp tn
    rcases Finset.mem_insert.mp th with eq | tu
    · subst t
      exact False.elim (B.R.ws edge)
    · exact ⟨tf,tu,edge⟩
  obtain ⟨af,au,wa⟩ := data a ha
  obtain ⟨bf,bu,wb⟩ := data b hb
  by_cases fa : G.adj B.f a = true
  · exact B.withFirst a b au bu af bf ab wa wb fa
  by_cases fb : G.adj B.f b = true
  · exact B.withFirst b a bu au bf af ab.symm wb wa fb
  have rank := B.wRank a b au bu af bf ab wa wb
  rw [bitOff _ _ _ fa,bitOff _ _ _ fb] at rank
  have lb := B.rankFloor B.w B.R.wu
  have hi := bitLe G a b
  omega

theorem doubleOff {i : I} (D : B.Double i) :
    G.adj B.x B.w ≠ true ∧ G.adj B.y B.w ≠ true := by
  have vi : B.v 0 ≠ B.v i := fun e => D.ne (B.D.inj e)
  have N := B.wNeighbors _ _ (B.D.inside 0) (B.D.inside i)
    (B.vf 0) (B.vf i) vi D.w0 D.wi
  have kill (t : Fin n) (tu : t ∈ B.F.U) (tf : t ≠ B.f) (notR : t ∉ B.D.rim) :
      G.adj t B.w ≠ true := by
    intro tw
    have tn : t ∈ nbr G B.H B.w := Finset.mem_filter.mpr
      ⟨Finset.mem_insert.mpr (Or.inr tu),(G.symm _ _).trans tw⟩
    rw [N] at tn
    simp only [Finset.mem_insert,Finset.mem_singleton] at tn
    rcases tn with eq | eq | eq
    · exact tf eq
    · exact notR (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,eq.symm⟩)
    · exact notR (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)
  exact ⟨kill _ B.R.xu B.R.xnf B.notRimX,kill _ B.R.yu B.R.ynf B.notRimY⟩

theorem doubleRank {i : I} (D : B.Double i) :
    G.trianglesAt B.w = 2 + bit G (B.v 0) (B.v i) := by
  have vi : B.v 0 ≠ B.v i := fun e => D.ne (B.D.inj e)
  rw [B.wRank _ _ (B.D.inside 0) (B.D.inside i) (B.vf 0) (B.vf i) vi D.w0 D.wi,
    bitBy _ _ _ (B.D.spoke 0),bitBy _ _ _ (B.D.spoke i)]

theorem pairedSide {i : I} (D : B.Double i) (k : Fin 2) :
    (B.mask B.x ∩ sideMask k.val).card ≤ 1 ∨ (B.mask B.y ∩ sideMask k.val).card ≤ 1 := by
  obtain ⟨xw,yw⟩ := B.doubleOff D
  have h := B.keepW k
  rw [bitOff _ _ _ xw,bitOff _ _ _ yw] at h
  exact h

theorem pairedOverlap {i : I} (D : B.Double i) :
    (B.mask B.x ∩ B.mask B.y).card ≤ 2 := by
  have cap (k : Fin 2) : ((B.mask B.x ∩ B.mask B.y) ∩ sideMask k.val).card ≤ 1 := by
    rcases B.pairedSide D k with ax | byy
    · apply Nat.le_trans _ ax
      apply Finset.card_le_card
      intro t ht
      obtain ⟨h,p⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,p⟩
    · apply Nat.le_trans _ byy
      apply Finset.card_le_card
      intro t ht
      obtain ⟨h,p⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).2,p⟩
  rw [← maskSplit]
  exact Nat.add_le_add (cap 0) (cap 1)

theorem noSameSide (D : B.Double 2) : False := by
  have subset : ({0,2} : Mask) ⊆ B.mask B.w ∩ sideMask 0 := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(B.memMask _ _).mpr D.w0,by decide⟩
    · exact Finset.mem_inter.mpr ⟨(B.memMask _ _).mpr D.wi,by decide⟩
  have enough := Finset.card_le_card subset
  rw [show ({0,2} : Mask).card = 2 by decide] at enough
  have ax : (B.mask B.x ∩ sideMask 0).card + bit G B.x B.y ≤ 1 :=
    B.keepY 0 (Nat.le_trans enough (Nat.le_add_right _ _))
  have byy : (B.mask B.y ∩ sideMask 0).card + bit G B.y B.x ≤ 1 :=
    B.keepX 0 (Nat.le_trans enough (Nat.le_add_right _ _))
  rw [bitRev G B.y B.x] at byy
  obtain ⟨xw,yw⟩ := B.doubleOff D
  obtain ⟨dx,dy,_⟩ := B.pairedDegrees xw yw
  have mx := maskSplit (B.mask B.x)
  have my := maskSplit (B.mask B.y)
  have bad : (B.mask B.x ∩ sideMask 1).card ≤ 1 ∨ (B.mask B.y ∩ sideMask 1).card ≤ 1 :=
    B.pairedSide D 1
  omega

#print axioms normalize
#print axioms pairedOverlap
#print axioms noSameSide
end Obstacle
end Formal384b.H11SinglePendant.Cycle
