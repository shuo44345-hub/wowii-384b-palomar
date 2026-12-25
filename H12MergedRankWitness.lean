module

public import H12MergedReflection

@[expose] public section

namespace H12Merged
open H12Profile1026Emitter (V degree nativeRankPull pullHypotheses holds)
open H12LexMinMatrix (Graph pull)
open H12TrueFin11TriangleRank (nativeRank verts)
open H12ExactKeeperClauses (FiveKeep)

private theorem pairCountMono (f g : V → V → Bool)
    (mono : ∀ x y, f x y = true → g x y = true) (l r : List V) :
    (l.flatMap (fun x => r.filter (f x))).length ≤
    (l.flatMap (fun x => r.filter (g x))).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have eq : (fun y => f a y && g a y) = f a := by
      funext y
      cases h : f a y
      · rfl
      · rw [mono a y h]
        rfl
    have step := List.length_filter_le (f a) (r.filter (g a))
    rw [List.filter_filter,eq] at step
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append]
    exact Nat.add_le_add step ih

/-- If every triangle at the first anchor could be reflected by swapping
    the two anchor names, its rank could not be strictly larger. -/
theorem rankWitness (G : Graph) (sym : ∀ i j, G i j = G j i)
    (loop : ∀ i, G i i = false) (adj : G 0 1 = true)
    (gt : nativeRank G 1 < nativeRank G 0) :
    ∃ x y : V, x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 ∧ x ≠ y ∧
      G 0 x = true ∧ G 0 y = true ∧ G x y = true ∧ G 1 x = false := by
  by_contra no
  let σ := Equiv.swap (0 : V) 1
  let F := pull G σ
  have er : nativeRank F 0 = nativeRank G 1 := by
    rw [nativeRankPull G sym 0 σ, show σ 0 = 1 from Equiv.swap_apply_left _ _]
  have shared (x y : V) (x0 : x ≠ 0) (x1 : x ≠ 1) (y0 : y ≠ 0) (y1 : y ≠ 1)
      (xy : x ≠ y) (a : G 0 x = true) (b : G 0 y = true) (c : G x y = true) :
      G 1 x = true := by
    cases e : G 1 x
    · exact False.elim (no ⟨x,y,x0,x1,y0,y1,xy,a,b,c,e⟩)
    · rfl
  have f0 : σ 0 = 1 := Equiv.swap_apply_left _ _
  have f1 : σ 1 = 0 := Equiv.swap_apply_right _ _
  have tri (x y : V) (a : G 0 x = true) (b : G 0 y = true) (c : G x y = true) :
      F 0 x = true ∧ F 0 y = true ∧ F x y = true := by
    have x0 : x ≠ 0 := by rintro rfl; rw [loop] at a; contradiction
    have y0 : y ≠ 0 := by rintro rfl; rw [loop] at b; contradiction
    have xy : x ≠ y := by rintro rfl; rw [loop] at c; contradiction
    change G (σ 0) (σ x) = true ∧ G (σ 0) (σ y) = true ∧ G (σ x) (σ y) = true
    have rev : G 1 0 = true := (sym 1 0).trans adj
    by_cases x1 : x = 1
    · subst x
      have fy : σ y = y := Equiv.swap_apply_of_ne_of_ne y0 (Ne.symm xy)
      rw [f0,f1,fy]
      exact ⟨rev,c,b⟩
    have fx : σ x = x := Equiv.swap_apply_of_ne_of_ne x0 x1
    by_cases y1 : y = 1
    · subst y
      rw [f0,f1,fx]
      exact ⟨(sym 1 x).trans c,rev,(sym x 0).trans a⟩
    have fy : σ y = y := Equiv.swap_apply_of_ne_of_ne y0 y1
    rw [f0,fx,fy]
    exact ⟨shared x y x0 x1 y0 y1 xy a b c,
      shared y x y0 y1 x0 x1 (Ne.symm xy) b a ((sym y x).trans c),c⟩
  have bound : nativeRank G 0 ≤ nativeRank F 0 := by
    unfold nativeRank
    apply pairCountMono
    intro x y h
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨lt,a⟩,b⟩,c⟩ := h
    obtain ⟨d,e,f⟩ := tri x y a b c
    exact ⟨⟨⟨lt,d⟩,e⟩,f⟩
  rw [er] at bound
  exact (not_lt_of_ge bound) gt

theorem pinTwo (x y : V) (x0 : x ≠ 0) (x1 : x ≠ 1) (y0 : y ≠ 0)
    (y1 : y ≠ 1) (xy : x ≠ y) :
    ∃ σ : Equiv.Perm V, σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = x ∧ σ 3 = y := by
  let p := Equiv.swap (2 : V) x
  have p0 : p 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm x0)
  have p1 : p 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm x1)
  have p2 : p 2 = x := Equiv.swap_apply_left _ _
  have t0 : (0 : V) ≠ p 3 := fun h => (by decide : (0 : V) ≠ 3) (p.injective (p0.trans h))
  have t1 : (1 : V) ≠ p 3 := fun h => (by decide : (1 : V) ≠ 3) (p.injective (p1.trans h))
  have tx : x ≠ p 3 := fun h => (by decide : (2 : V) ≠ 3) (p.injective (p2.trans h))
  refine ⟨p.trans (Equiv.swap (p 3) y),?_,?_,?_,?_⟩
  · rw [Equiv.trans_apply,p0]
    exact Equiv.swap_apply_of_ne_of_ne t0 (Ne.symm y0)
  · rw [Equiv.trans_apply,p1]
    exact Equiv.swap_apply_of_ne_of_ne t1 (Ne.symm y1)
  · rw [Equiv.trans_apply,p2]
    exact Equiv.swap_apply_of_ne_of_ne tx xy
  · exact Equiv.swap_apply_left _ _

theorem reflectUnequal (G : Graph) (sym : ∀ i j, G i j = G j i)
    (loop : ∀ i, G i i = false) (adj : G 0 1 = true)
    (mn : ∀ x, 3 ≤ degree G x) (gt : nativeRank G 1 < nativeRank G 0)
    (no : ¬ FiveKeep G) : ∃ out, holds out full := by
  obtain ⟨x,y,x0,x1,y0,y1,xy,a,b,c,d⟩ := rankWitness G sym loop adj gt
  obtain ⟨σ,f0,f1,f2,f3⟩ := pinTwo x y x0 x1 y0 y1 xy
  obtain ⟨s,l,edge,m,_,n⟩ := pullHypotheses G sym loop adj mn gt no σ f0 f1
  exact pinnedReflection (pull G σ) s l edge m
    (by simpa only [pull,f0,f2] using a) (by simpa only [pull,f0,f3] using b)
    (by simpa only [pull,f2,f3] using c) (by simpa only [pull,f1,f2] using d) n

#print axioms H12Merged.rankWitness
#print axioms H12Merged.pinTwo
#print axioms H12Merged.reflectUnequal
end H12Merged
