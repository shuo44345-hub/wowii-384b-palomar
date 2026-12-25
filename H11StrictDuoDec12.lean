module

public import H11StrictSingleDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n} {A B : Nodes n} {a b : Fin n}

def rest (G : Graph n) (A : Nodes n) (b : Fin n) := A \ nbr G A b

theorem restIn (G : Graph n) (A : Nodes n) (b : Fin n) : rest G A b ⊆ A :=
  Finset.sdiff_subset

theorem restOff (G : Graph n) {A : Nodes n} {b v : Fin n} (h : v ∈ rest G A b) :
    G.adj b v ≠ true := fun e =>
  (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨restIn G A b h,e⟩)

/-- The two fragile vertices sit on opposite sides. -/
structure Duo (G : Graph n) (A B : Nodes n) (a b : Fin n) : Prop where
  C : Counter G A B
  left : fragile G A = {a}
  right : fragile G B = {b}

namespace Duo
variable (D : Duo G A B a b)
include D

theorem swap : Duo G B A b a := ⟨D.C.swap,D.right,D.left⟩

theorem fa : a ∈ fragile G A := by rw [D.left]; simp

theorem aa : a ∈ A := fragIn G A D.fa

theorem centers : Centers G A B (nbr G B a) := D.C.oneCenter D.left

theorem three : (rest G A b).card = 3 := by
  have size : (rest G A b).card + 2 = A.card := D.swap.centers.size
  rw [D.C.five] at size
  omega

theorem dis : Disjoint (rest G A b) (rest G B a) :=
  D.C.apart.mono (restIn _ _ _) (restIn _ _ _)

theorem six : (rest G A b ∪ rest G B a).card = 6 := by
  rw [Finset.card_union_of_disjoint D.dis,D.three,D.swap.three]

theorem inside : rest G A b ∪ rest G B a ⊆ A ∪ B :=
  Finset.union_subset_union (restIn _ _ _) (restIn _ _ _)

theorem four : (B.erase b).card = 4 := by
  rw [Finset.card_erase_of_mem D.swap.aa,D.C.swap.five]

theorem reduced {x : Fin n} (xr : x ∈ rest G A b) : Thin G (B.erase b) x := by
  apply (D.swap.centers.thin x xr).restrict
  intro y yb xy
  refine Finset.mem_erase.mpr ⟨?_,yb⟩
  intro eq
  subst y
  exact restOff G xr ((G.symm _ _).trans xy)

/-- Even if b is a center one may pad the remaining centers up to two. -/
theorem atMostThree : edgeCount G (B.erase b) ≤ 3 := by
  have sub : (nbr G B a).erase b ⊆ B.erase b := by
    intro y hy
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨ne,(Finset.mem_filter.mp h).1⟩
  have lo : ((nbr G B a).erase b).card ≤ 2 :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans D.centers.two.le
  obtain ⟨K,extend,inside,two⟩ := Finset.exists_subsuperset_card_eq sub lo
    (show 2 ≤ (B.erase b).card by rw [D.four]; decide)
  have Z : Centers G A (B.erase b) K := by
    refine ⟨D.C.apart.symm.mono (Finset.erase_subset _ _) (Finset.Subset.refl _),inside,two,?_⟩
    intro x hx
    obtain ⟨h,out⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨ne,xb⟩ := Finset.mem_erase.mp h
    exact D.centers.thin x (Finset.mem_sdiff.mpr ⟨xb,fun m =>
      out (extend (Finset.mem_erase.mpr ⟨ne,m⟩))⟩)
  have le := Z.budget
  rw [D.four] at le
  omega

theorem seven {x : Fin n} (xr : x ∈ rest G A b) : G.trianglesAt x ≤ 7 := by
  have le := (D.reduced xr).bound
  rw [D.four] at le
  have cap := D.atMostThree
  omega

theorem notAdjacent : G.adj a b ≠ true := by
  intro edge
  have out : a ∉ rest G A b ∪ rest G B a := by
    intro h
    rcases Finset.mem_union.mp h with l | r
    · exact restOff G l ((G.symm _ _).trans edge)
    · exact D.C.outside D.aa (restIn _ _ _ r)
  have sub : insert a (rest G A b ∪ rest G B a) ⊆ A ∪ B := by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | h
    · subst y; exact D.C.leftIn D.aa
    · exact D.inside h
  have cap := D.C.cap _ 6 sub (by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | h
    · subst y; exact (D.C.shape a D.fa).2.2.2.trans (by decide)
    rcases Finset.mem_union.mp h with l | r
    · exact D.seven l
    · exact D.swap.seven r)
  rw [Finset.card_insert_of_notMem out,D.six] at cap
  omega

theorem inRest : a ∈ rest G A b :=
  Finset.mem_sdiff.mpr ⟨D.aa,fun h => D.swap.notAdjacent (Finset.mem_filter.mp h).2⟩

theorem findSeven : (∃ x ∈ rest G A b, G.trianglesAt x = 7) ∨
    (∃ x ∈ rest G B a, G.trianglesAt x = 7) := by
  by_contra no
  have cap := D.C.cap _ 5 D.inside (by
    intro x hx
    rcases Finset.mem_union.mp hx with l | r
    · have ne : G.trianglesAt x ≠ 7 := fun eq => no (Or.inl ⟨x,l,eq⟩)
      have le := D.seven l
      omega
    · have ne : G.trianglesAt x ≠ 7 := fun eq => no (Or.inr ⟨x,r,eq⟩)
      have le := D.swap.seven r
      omega)
  rw [D.six] at cap
  omega

end Duo
#print axioms Duo.notAdjacent
#print axioms Duo.findSeven
end Formal384b.H11Strict
