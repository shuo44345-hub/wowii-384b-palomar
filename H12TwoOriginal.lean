module

public import H12TwoCapacity
public import H12TwoPick

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn)
variable {n : Nat} {G : Graph n}

/-- Keep five actual high vertices and all external vertices. -/
theorem highFive (H K : Finset (Fin n)) (twelve : H.card = 12)
    (sub : K ⊆ H) (five : K.card = 5)
    (paid : ∀ v ∈ H, v ∉ K → 2 ≤ degreeOn G K v) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  let S := H \ K
  let O : VertexSet n := fun v => decide (v ∈ S)
  have size : cardinal O = 7 := by
    let L := (List.finRange n).filter O
    have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
    have eq : L.toFinset = S := by ext x; simp [L,O]
    change L.length = 7
    rw [← List.toFinset_card_of_nodup nd,eq]
    exact (Finset.card_sdiff_of_subset sub).trans (by rw [twelve,five])
  have keep (v w) (h : w ∈ neigh G v K) : O w = false := by
    have wk := (Finset.mem_filter.mp h).1
    simp [O,S,wk]
  have om : Omittable G O := by
    intro v hv
    have vs : v ∈ S := by simpa [O] using hv
    obtain ⟨vh,vk⟩ := Finset.mem_sdiff.mp vs
    have bound : 1 < (neigh G v K).card := paid v vh vk
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp bound
    exact ⟨a,b,ne,(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,
      keep v a ha,keep v b hb⟩
  have comp := cardinal_complement O
  have bound := (gammaTwo_spec G).2 _ ((omittable_complement_iff G _).mp om)
  exact ⟨O,om,size,by omega⟩

theorem Twin.seven {A : Physical G} (T : Twin A) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  obtain ⟨B,hb⟩ := T.frame.four
  change B ⊆ T.U ∧ B.card = 4 ∧ (∃ p ∈ T.P, p ∈ B) ∧ (∃ r ∈ T.R, r ∈ B) ∧
    ∀ w ∈ T.U, w ∉ B → 2 ≤ (G.adj w A.s).toNat + degreeOn G B w at hb
  obtain ⟨bu,bc,⟨p,hp,bp⟩,⟨r,hr,br⟩,ok⟩ := hb
  have out : A.s ∉ B := fun h => T.hubOut (bu h)
  refine highFive A.H (insert A.s B) A.twelve (Finset.insert_subset A.hs (bu.trans T.sub))
    (by rw [Finset.card_insert_of_notMem out,bc]) ?_
  intro v hv off
  have ns : v ≠ A.s := fun e => off (Finset.mem_insert.mpr (Or.inl e))
  have no : v ∉ B := fun h => off (Finset.mem_insert_of_mem h)
  rw [degInsert _ _ _ _ out]
  by_cases ex : v = T.x
  · subst v
    have pos := degPos G T.x p B bp (Finset.mem_filter.mp hp).2
    rw [G.symm T.x A.s,T.sx]
    change 2 ≤ 1 + _
    omega
  by_cases ey : v = T.y
  · subst v
    have pos := degPos G T.y r B br (Finset.mem_filter.mp hr).2
    rw [G.symm T.y A.s,T.sy]
    change 2 ≤ 1 + _
    omega
  exact ok v ((T.mem v).mpr ⟨ey,ex,ns,hv⟩) no

/-- The two neighbors need not be certified as the only cubic neighbors;
    this follows already from supported edges and distinct true ranks. -/
theorem Physical.sevenOfTwo (A : Physical G) (x y : Fin n)
    (hx : x ∈ A.H.erase A.s) (hy : y ∈ A.H.erase A.s) (ne : x ≠ y)
    (sx : G.adj A.s x = true) (sy : G.adj A.s y = true)
    (cx : degreeOn G A.H x = 3) (cy : degreeOn G A.H y = 3) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  obtain ⟨T⟩ := A.orient x y hx hy ne sx sy cx cy
  exact T.seven

#print axioms Formal384b.H12Two.highFive
#print axioms Formal384b.H12Two.Twin.seven
#print axioms Formal384b.H12Two.Physical.sevenOfTwo
end Formal384b.H12Two
