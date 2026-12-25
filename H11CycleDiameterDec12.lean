module

public import H11CycleSingleDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}

/-- Negation modulo six exchanges the two pairs of remaining
endpoints between the antipodal w contacts. -/
def partner (i : I) : I := ⟨(6 - i.val) % 6,Nat.mod_lt _ (by decide)⟩
def pivot (i : I) : I := if i.val = 1 ∨ i.val = 5 then 3 else 0

theorem partnerInj : Function.Injective partner := by
  have inv : ∀ i : I, partner (partner i) = i := by decide
  intro i j eq
  exact (inv i).symm.trans ((congrArg partner eq).trans (inv j))

theorem partnerLaw : ∀ i : I, i ≠ 0 → i ≠ 3 →
    partner i ≠ 0 ∧ partner i ≠ 3 ∧ (pivot i = 0 ∨ pivot i = 3) ∧
    ∀ t : I, ¬ near t (pivot i) → ¬ near t i → t = partner i := by decide +kernel

theorem diameter03 : ∀ t : I, near t 0 ∨ near t 3 := by decide

theorem diameter14 : ∀ t : I, near t 1 ∨ near t 4 := by decide

theorem diameter30 (t : I) : near t 3 ∨ near t 0 := (diameter03 t).symm

namespace Obstacle
variable (B : Obstacle G)

theorem oppositeAvoid (i j : I) (wi : G.adj B.w (B.v i) = true)
    (cover : ∀ t : I, near t i ∨ near t j) (edge : G.adj B.x B.y = true) :
    j ∉ B.mask B.x ∪ B.mask B.y := by
  intro h
  rcases Finset.mem_union.mp h with xj | yj
  · obtain ⟨t,di,dj,_⟩ := B.flip.bareFromPair i j wi (Or.inl ⟨(G.symm _ _).trans edge,xj⟩)
    exact (cover t).elim di dj
  · obtain ⟨t,di,dj,_⟩ := B.bareFromPair i j wi (Or.inl ⟨edge,yj⟩)
    exact (cover t).elim di dj

theorem noCommonPair (i j : I) (wi : G.adj B.w (B.v i) = true)
    (cover : ∀ t : I, near t i ∨ near t j) (ij : i ≠ j) :
    ¬ (i ∈ B.mask B.x ∧ j ∈ B.mask B.x) ∧ ¬ (i ∈ B.mask B.y ∧ j ∈ B.mask B.y) := by
  constructor
  · rintro ⟨xi,xj⟩
    obtain ⟨t,di,dj,_⟩ := B.flip.bareFromPair i j wi (Or.inr ⟨ij,xi,xj⟩)
    exact (cover t).elim di dj
  · rintro ⟨yi,yj⟩
    obtain ⟨t,di,dj,_⟩ := B.bareFromPair i j wi (Or.inr ⟨ij,yi,yj⟩)
    exact (cover t).elim di dj

theorem independentGap {i : I} (D : B.Double i) (off : G.adj B.x B.y ≠ true) :
    (B.mask B.x).card + (B.mask B.y).card ≥ 7 ∧
    (Finset.univ \ (B.mask B.x ∪ B.mask B.y)).card ≤ 1 := by
  obtain ⟨xw,yw⟩ := B.doubleOff D
  obtain ⟨_,_,sum⟩ := B.pairedDegrees xw yw
  rw [bitOff _ _ _ off] at sum
  have cap := B.pairedOverlap D
  have sizes := Finset.card_union_add_card_inter (B.mask B.x) (B.mask B.y)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem noDiameter (D : B.Double 3) : False := by
  by_cases edge : G.adj B.x B.y = true
  · have z0 := B.oppositeAvoid 3 0 D.wi diameter30 edge
    have z3 := B.oppositeAvoid 0 3 D.w0 diameter03 edge
    let C : Mask := Finset.univ \ {0,3}
    have size : C.card = 4 := by unfold C; decide
    have side : B.mask B.x ∪ B.mask B.y ⊆ C := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
      intro h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact z0 hi
      · exact z3 hi
    have nz (i : I) (hi : i ∈ B.mask B.y) : i ≠ 0 ∧ i ≠ 3 := by
      have out := (Finset.mem_sdiff.mp (side (Finset.mem_union.mpr (Or.inr hi)))).2
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using out
    have inside : B.mask B.x ∪ (B.mask B.y).image partner ⊆ C := by
      intro i hi
      rcases Finset.mem_union.mp hi with xi | yi
      · exact side (Finset.mem_union.mpr (Or.inl xi))
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp yi
      obtain ⟨a,b,_⟩ := partnerLaw j (nz j hj).1 (nz j hj).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [a,b]⟩
    have dj : Disjoint (B.mask B.x) ((B.mask B.y).image partner) := by
      apply Finset.disjoint_left.mpr
      intro t ht hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨_,_,pivotCase,unique⟩ := partnerLaw j (nz j hj).1 (nz j hj).2
      have hit : G.adj B.w (B.v (pivot j)) = true := by
        rcases pivotCase with h | h
        · rw [h]
          exact D.w0
        · rw [h]
          exact D.wi
      obtain ⟨u,di,dj,miss,_⟩ := B.bareFromPair (pivot j) j hit (Or.inl ⟨edge,hj⟩)
      exact miss ((unique u di dj).symm ▸ ht)
    have cap := Finset.card_le_card inside
    rw [Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ partnerInj,size] at cap
    obtain ⟨xw,yw⟩ := B.doubleOff D
    have low := (B.pairedDegrees xw yw).2.2
    rw [bitBy _ _ _ edge] at low
    omega
  · have cap := (B.independentGap D edge).2
    obtain ⟨t,tx,ty,far0,_⟩ := B.bareFromTriple 0 (Or.inl D.w0)
    obtain ⟨u,ux,uy,far3,_⟩ := B.bareFromTriple 3 (Or.inl D.wi)
    have eq := Finset.card_le_one.mp cap t
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim tx ty⟩) u
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_union.mp h).elim ux uy⟩)
    subst u
    exact (diameter03 t).elim far0 far3

#print axioms noDiameter
end Obstacle
end Formal384b.H11SinglePendant.Cycle
