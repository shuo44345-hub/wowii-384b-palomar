module

public import HAnySpare

@[expose] public section

namespace Formal384b.HubPath
open H11SinglePendant (actualHigh actualHighCard memHigh)
variable {n : Nat}

theorem ordinary (G : Graph n) (q : triangleValueCount G ≤ G.highCount) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  obtain ⟨A,B,a,b,count⟩ := maxcut_degree_three_partition G G.high
    (fun _ high => of_decide_eq_true high)
  change cardinal A + cardinal B = G.highCount at count
  apply (target_iff_omittable G).mpr
  by_cases larger : cardinal B ≤ cardinal A
  · exact ⟨A,a,by omega⟩
  exact ⟨B,b,by omega⟩

theorem wedge (G : Graph n) (ord : 2 < n) (con : Connected G) :
    ∃ x a b, a ≠ b ∧ G.adj x a = true ∧ G.adj x b = true := by
  by_contra none
  have near (u v) (path : Reach G u v) : u = v ∨ G.adj u v = true := by
    induction path with
    | refl => exact .inl rfl
    | @step v w _ edge ih =>
      rcases ih with e|uv
      · subst u; exact .inr edge
      left
      by_contra ne
      exact none ⟨v,u,w,ne,(G.symm v u).trans uv,edge⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,ord⟩
  exact none ⟨a,b,c,by simp [b,c],(near _ _ (con a b)).resolve_left (by simp [a,b]),
    (near _ _ (con a c)).resolve_left (by simp [a,c])⟩

theorem tiny (G : Graph n) (ord : 2 < n) (con : Connected G)
    (q : triangleValueCount G ≤ 2) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  obtain ⟨x,a,b,ne,xa,xb⟩ := wedge G ord con
  let O : VertexSet n := fun u => decide (u ∈ ({x} : Finset (Fin n)))
  have card : cardinal O = 1 := by rw [markCard,Finset.card_singleton]
  refine (target_iff_omittable G).mpr ⟨O,?_,by omega⟩
  intro u hu
  have eq : u = x := by simpa [O] using hu
  subst u
  exact ⟨a,b,ne,xa,xb,by simp [O,(H12Two.edgeNe G xa).symm],
    by simp [O,(H12Two.edgeNe G xb).symm]⟩

theorem large (G : Graph n) (high : 0 < G.highCount) : 4 ≤ n := by
  rw [← actualHighCard] at high
  obtain ⟨x,hx⟩ := Finset.card_pos.mp high
  rw [memHigh] at hx
  have lim := H12Trim.strictDegree G Finset.univ x (Finset.mem_univ _)
  rw [H12Bare.internal_degree G Finset.univ x (fun _ _ => Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at lim
  omega

theorem hard (G : Graph n) (ord : 2 < n) (con : Connected G)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) :
    4 ≤ n ∧ 0 < G.highCount ∧ G.highCount+1 ≤ triangleValueCount G := by
  have wide : ¬ triangleValueCount G ≤ G.highCount := fun h => bad (ordinary G h)
  have many : ¬ triangleValueCount G ≤ 2 := fun h => bad (tiny G ord con h)
  have cap := G.triangleValueCount_le_highCount_add_two
  have high : 0 < G.highCount := by omega
  exact ⟨large G high,high,by omega⟩

#print axioms Formal384b.HubPath.ordinary
#print axioms Formal384b.HubPath.tiny
#print axioms Formal384b.HubPath.hard
end Formal384b.HubPath
