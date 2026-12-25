module

public import H11StrictPartitionDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n} {N S : Nodes n} {x y z : Fin n}

theorem edgeMono (G : Graph n) (sub : S ⊆ N) : edgeCount G S ≤ edgeCount G N := by
  have le : (∑ v ∈ S, degreeOn G S v) ≤ ∑ v ∈ N, degreeOn G N v := by
    calc
      _ ≤ ∑ v ∈ S, degreeOn G N v := Finset.sum_le_sum (fun v _ => degreeMono G sub v)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [twiceEdges,twiceEdges] at le
  omega

theorem trueRank (G : Graph n) (x : Fin n) :
    G.trianglesAt x = edgeCount G (nbr G Finset.univ x) :=
  actualLinkEdges G Finset.univ x (Finset.mem_univ _) (fun _ _ _ _ _ => Finset.mem_univ _)

theorem allNeighbors (G : Graph n) (N : Nodes n) (x : Fin n) (size : N.card ≤ degreeOn G N x) :
    ∀ y ∈ N, G.adj x y = true := by
  have eq : nbr G N x = N := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) size
  intro y hy
  exact (Finset.mem_filter.mp (show y ∈ nbr G N x by rwa [eq])).2

/-- At most one actual neighbor lies outside the specified pool N. -/
def Thin (G : Graph n) (N : Nodes n) (x : Fin n) : Prop :=
  ∀ a b, G.adj x a = true → G.adj x b = true → a ∉ N → b ∉ N → a = b

theorem thinOff (G : Graph n) (N : Nodes n) (x : Fin n) :
    Thin G N x ↔ off G N x ≤ 1 := by
  change _ ↔ (nbr G (Finset.univ \ N) x).card ≤ 1
  rw [Finset.card_le_one]
  constructor
  · intro t a ha b hb
    obtain ⟨ao,xa⟩ := Finset.mem_filter.mp ha
    obtain ⟨bo,xb⟩ := Finset.mem_filter.mp hb
    exact t a b xa xb (Finset.mem_sdiff.mp ao).2 (Finset.mem_sdiff.mp bo).2
  · intro f a b xa xb ao bo
    exact f a (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ao⟩,xa⟩)
      b (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bo⟩,xb⟩)

namespace Thin

theorem restrict (t : Thin G N x) (inside : ∀ y ∈ N, G.adj x y = true → y ∈ S) :
    Thin G S x := by
  intro a b xa xb ao bo
  exact t _ _ xa xb (fun h => ao (inside _ h xa)) (fun h => bo (inside _ h xb))

theorem internal (t : Thin G N x) (dis : Disjoint S N) : degreeOn G S x ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨as',xa⟩ := Finset.mem_filter.mp ha
  obtain ⟨bs,xb⟩ := Finset.mem_filter.mp hb
  exact t _ _ xa xb (fun h => Finset.disjoint_left.mp dis as' h)
    (fun h => Finset.disjoint_left.mp dis bs h)

theorem split (t : Thin G N x) (out : z ∉ N) (edge : G.adj x z = true) :
    G.trianglesAt x = edgeCount G (nbr G N x) + degreeOn G (nbr G N x) z := by
  have eq : nbr G Finset.univ x = insert z (nbr G N x) := by
    ext y
    simp only [nbr,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro xy
      by_cases h : y ∈ N
      · exact Or.inr ⟨h,xy⟩
      · exact Or.inl (t y z xy edge h out)
    · rintro (rfl|h)
      · exact edge
      · exact h.2
  rw [trueRank,eq,edgeInsert G (nbr G N x) z (fun h => out (Finset.mem_filter.mp h).1)]

theorem bound (t : Thin G N x) : G.trianglesAt x ≤ edgeCount G N + N.card := by
  by_cases ex : ∃ z, z ∉ N ∧ G.adj x z = true
  · obtain ⟨z,out,edge⟩ := ex
    rw [t.split out edge]
    exact Nat.add_le_add (edgeMono G (Finset.filter_subset _ _))
      ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))
  · have sub : nbr G Finset.univ x ⊆ N := by
      intro y hy
      by_contra yo
      exact ex ⟨y,yo,(Finset.mem_filter.mp hy).2⟩
    rw [trueRank]
    exact (edgeMono G sub).trans (Nat.le_add_right _ _)

structure Full (G : Graph n) (N : Nodes n) (x z : Fin n) : Prop where
  out : z ∉ N
  edge : G.adj x z = true
  seen : ∀ y ∈ N, G.adj x y = true
  other : ∀ y ∈ N, G.adj z y = true

theorem tight (t : Thin G N x) (pos : 0 < N.card)
    (eq : G.trianglesAt x = edgeCount G N + N.card) : ∃ z, Full G N x z := by
  have ex : ∃ z, z ∉ N ∧ G.adj x z = true := by
    by_contra fail
    have sub : nbr G Finset.univ x ⊆ N := by
      intro y hy
      by_contra yo
      exact fail ⟨y,yo,(Finset.mem_filter.mp hy).2⟩
    have cap := edgeMono G sub
    rw [trueRank] at eq
    omega
  obtain ⟨z,out,edge⟩ := ex
  rw [t.split out edge] at eq
  have le1 : edgeCount G (nbr G N x) ≤ edgeCount G N := edgeMono G (Finset.filter_subset _ _)
  have le2 : degreeOn G (nbr G N x) z ≤ (nbr G N x).card := Finset.card_filter_le _ _
  have le3 : (nbr G N x).card ≤ N.card := Finset.card_filter_le _ _
  have full : N.card ≤ degreeOn G N x := by change N.card ≤ (nbr G N x).card; omega
  have other : N.card ≤ degreeOn G N z :=
    (show N.card ≤ degreeOn G (nbr G N x) z by omega).trans
      (degreeMono G (Finset.filter_subset _ _) z)
  exact ⟨z,out,edge,allNeighbors G N x full,allNeighbors G N z other⟩

theorem twin (t : Thin G N z) (out : x ∉ N) (full : Full G N x z) :
    G.trianglesAt z = edgeCount G N + N.card := by
  have nb : nbr G N z = N := by
    ext y
    simp only [nbr,Finset.mem_filter]
    exact ⟨And.left,fun h => ⟨h,full.other _ h⟩⟩
  have dx : degreeOn G N x = N.card := by
    have eq : nbr G N x = N := by
      ext y
      simp only [nbr,Finset.mem_filter]
      exact ⟨And.left,fun h => ⟨h,full.seen _ h⟩⟩
    exact congrArg Finset.card eq
  rw [t.split out ((G.symm _ _).trans full.edge),nb,dx]

end Thin
#print axioms Thin.bound
#print axioms Thin.tight
#print axioms Thin.twin
end Formal384b.H11Strict
