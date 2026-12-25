module

public import H11J7TestsDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven.Counter
open H11Rank Cycle
variable {n : Nat} {G : Graph n} (B : Counter G)

theorem xm : B.X ⊆ B.M := Finset.subset_union_left
theorem ym : B.Y ⊆ B.M := Finset.subset_union_right

theorem smallX (two : B.X.card = 2) :
    G.adj B.x B.y = true ∧ degreeOn G B.H B.x = 3 := by
  have low : 3 ≤ degreeOn G B.H B.x := internalFloor B.A B.x B.xu
  have d := B.degreeX
  rw [two] at d
  have cap := bitLe G B.x B.y
  refine ⟨?_,by omega⟩
  by_contra no
  rw [bitOff _ _ _ no] at d
  omega

theorem biggerY (two : B.X.card = 2) : 3 ≤ B.Y.card := by
  by_contra small
  have lx := B.floor B.x B.xu
  have ly := B.floor B.y B.yu
  have ne := B.diff _ _ B.xu B.yu B.xy
  have capX := atMostOneEdge G B.X two.le
  have capY := atMostOneEdge G B.Y (by omega)
  have m := B.sizes.2.2
  have sum : B.M.card + (B.X ∩ B.Y).card = B.X.card + B.Y.card :=
    Finset.card_union_add_card_inter _ _
  have rx := B.rankX
  have ry := B.rankY
  rw [if_pos (B.smallX two).1] at rx ry
  omega

theorem lowRows : (B.R.filter (fun t => (B.N t).card = 2)).card ≤ 2 := by
  obtain ⟨inj,lb,_⟩ := rankFacts B.A
  apply rankCapacity G B.F.U _ 2 inj lb
  · intro t ht
    exact B.ju (B.rj (Finset.mem_filter.mp ht).1)
  · intro t ht
    obtain ⟨tr,two⟩ := Finset.mem_filter.mp ht
    exact (B.cubic t (B.ju (B.rj tr)) (by rw [B.degreeR t tr,two])).2

theorem oneLow (two : B.X.card = 2) : (B.R.filter (fun t => (B.N t).card = 2)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ar,da⟩ := Finset.mem_filter.mp ha
  obtain ⟨br,db⟩ := Finset.mem_filter.mp hb
  by_contra ab
  have x4 := (B.twoSlots a b B.x (B.ju (B.rj ar)) (B.ju (B.rj br)) B.xu ab
    (fun h => B.outX (h.symm ▸ B.rj ar)) (fun h => B.outX (h.symm ▸ B.rj br))
    (by rw [B.degreeR a ar,da]) (by rw [B.degreeR b br,db])).2
  have d := (B.smallX two).2
  omega

structure Triple (B : Counter G) where
  b : Fin n
  two : B.X.card = 2
  m : B.M.card = 3
  all : B.Y = insert b B.X
  bo : b ∉ B.X
  hit : ∃ z ∈ B.X, G.adj b z = true

theorem makeTriple (m : B.M.card = 3) (two : B.X.card = 2) : Nonempty B.Triple := by
  have low := B.biggerY two
  have eq := Finset.eq_of_subset_of_card_le B.ym (show B.M.card ≤ B.Y.card by omega)
  have sub : B.X ⊆ B.Y := by rw [eq]; exact B.xm
  have card : (B.Y \ B.X).card = 1 := by rw [Finset.card_sdiff_of_subset sub,eq,m,two]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp card
  obtain ⟨byy,bo⟩ := Finset.mem_sdiff.mp (show b ∈ B.Y \ B.X by rw [hb]; simp)
  have all : B.Y = insert b B.X := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨byy,sub⟩)
    rw [Finset.card_insert_of_notMem bo,two,eq,m]
  have ne := B.edgesNe
  rw [all,edgeInsert G _ b bo] at ne
  have pos : 0 < (nbr G B.X b).card := by
    change 0 < degreeOn G B.X b
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
  obtain ⟨zx,bz⟩ := Finset.mem_filter.mp hz
  exact ⟨⟨b,two,m,all,bo,z,zx,bz⟩⟩

theorem orientTriple (m : B.M.card = 3) : ∃ C : Counter G, Nonempty C.Triple := by
  obtain ⟨x,y,_⟩ := B.sizes
  by_cases two : B.X.card = 2
  · exact ⟨B,B.makeTriple m two⟩
  have ty : B.Y.card = 2 := by
    by_contra big
    have h1 := Finset.eq_of_subset_of_card_le B.xm (show B.M.card ≤ B.X.card by omega)
    have h2 := Finset.eq_of_subset_of_card_le B.ym (show B.M.card ≤ B.Y.card by omega)
    exact B.listsNe (h1.trans h2.symm)
  exact ⟨B.flip,B.flip.makeTriple (by rw [B.flipM,m]) ty⟩

#print axioms oneLow
#print axioms orientTriple
end Formal384b.H11SinglePendant.Seven.Counter
