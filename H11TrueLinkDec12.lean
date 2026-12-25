module

public import H11NativeLonePairDec12

@[expose] public section

/-! Exact true link formula: count each U-link edge once, then add
the actual hub bonus. Equality in the internal degree-product bound
forces a genuinely complete link. -/
namespace Formal384b.H11Rank
variable {n : Nat}

def nbr (G : Graph n) (W : Finset (Fin n)) (x : Fin n) :=
  W.filter (fun y => G.adj x y = true)

def oriented (G : Graph n) (x y : Fin n) : Nat :=
  if x.val < y.val ∧ G.adj x y = true then 1 else 0

def edgeCount (G : Graph n) (W : Finset (Fin n)) : Nat :=
  ∑ x ∈ W, ∑ y ∈ W, oriented G x y

theorem lengthFlatRows {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]

theorem orientedPairs (G : Graph n) (L : List (Fin n)) (nd : L.Nodup) :
    pairCount (fun x y : Fin n => decide (x.val < y.val) && G.adj x y) L =
      edgeCount G L.toFinset := by
  have row (x : Fin n) :
      (L.filter (fun y => decide (x.val < y.val) && G.adj x y)).length =
      ∑ y ∈ L.toFinset, oriented G x y := by
    let R := L.filter (fun y => decide (x.val < y.val) && G.adj x y)
    have nr : R.Nodup := List.filter_sublist.nodup nd
    have eq : R.toFinset = L.toFinset.filter (fun y => x.val < y.val ∧ G.adj x y = true) := by
      ext y
      simp [R,and_assoc]
    change R.length = _
    rw [← List.toFinset_card_of_nodup nr,eq,Finset.card_filter]
    rfl
  unfold pairCount edgeCount
  rw [lengthFlatRows,List.sum_toFinset _ nd]
  simp only [row]

theorem degreeSplit (G : Graph n) (W : Finset (Fin n)) (x : Fin n) :
    degreeOn G W x = (∑ y ∈ W, oriented G x y) + (∑ y ∈ W, oriented G y x) := by
  unfold degreeOn
  rw [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases xy : x.val < y.val
  · have yx : ¬ y.val < x.val := by omega
    simp [oriented,xy,yx]
  by_cases yx : y.val < x.val
  · simp [oriented,xy,yx,G.symm y x]
  have eq : x = y := Fin.ext (by omega)
  subst y
  simp [oriented,G.loopless]

theorem twiceEdges (G : Graph n) (W : Finset (Fin n)) :
    (∑ x ∈ W, degreeOn G W x) = 2 * edgeCount G W := by
  simp only [degreeSplit,Finset.sum_add_distrib]
  have rev : (∑ x ∈ W, ∑ y ∈ W, oriented G y x) =
      ∑ x ∈ W, ∑ y ∈ W, oriented G x y := Finset.sum_comm
  rw [rev]
  unfold edgeCount
  omega

theorem edgeInsert (G : Graph n) (W : Finset (Fin n)) (s : Fin n) (out : s ∉ W) :
    edgeCount G (insert s W) = edgeCount G W + degreeOn G W s := by
  have loop : oriented G s s = 0 := by simp [oriented]
  rw [degreeSplit]
  unfold edgeCount
  simp only [Finset.sum_insert out,loop,Finset.sum_add_distrib]
  omega

theorem actualLinkEdges (G : Graph n) (H : Finset (Fin n)) (x : Fin n)
    (hx : x ∈ H) (support : Supported G H x) :
    G.trianglesAt x = edgeCount G (nbr G H x) := by
  let J := induced G H
  let L := J.neighbors x
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have eq : L.toFinset = nbr G H x := by
    ext y
    by_cases hy : y ∈ H <;> simp [L,J,induced,hx,hy,Graph.neighbors,nbr]
  rw [actualRank G H x hx support,Graph.trianglesAt_eq_neighborPairs,orientedPairs J L nd,eq]
  unfold edgeCount
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  have yh := (Finset.mem_filter.mp hy).1
  have zh := (Finset.mem_filter.mp hz).1
  simp [oriented,J,induced,yh,zh]

/-- The s-f edge may be present or absent. A paid f gets exactly
one extra triangle for each of its U-neighbors adjacent to s. -/
theorem splitHubRank (G : Graph n) (U : Finset (Fin n)) (s f : Fin n)
    (out : s ∉ U) (fu : f ∈ U) (support : Supported G (insert s U) f) :
    G.trianglesAt f = edgeCount G (nbr G U f) +
      (if G.adj f s = true then degreeOn G (nbr G U f) s else 0) := by
  rw [actualLinkEdges G _ f (Finset.mem_insert.mpr (Or.inr fu)) support]
  have off : s ∉ nbr G U f := fun h => out (Finset.mem_filter.mp h).1
  have eq : nbr G (insert s U) f =
      if G.adj f s = true then insert s (nbr G U f) else nbr G U f := by
    unfold nbr
    rw [Finset.filter_insert]
  rw [eq]
  split
  · exact edgeInsert G _ s off
  · simp

theorem completeOfFull (G : Graph n) (W : Finset (Fin n))
    (full : W.card * (W.card - 1) ≤ 2 * edgeCount G W) :
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.adj x y = true := by
  have sub (x : Fin n) : nbr G W x ⊆ W.erase x := by
    intro z hz
    obtain ⟨zw,edge⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨(H11SinglePendant.edgeNe G edge).symm,zw⟩
  have upper (x : Fin n) (hx : x ∈ W) : degreeOn G W x ≤ W.card - 1 := by
    rw [← Finset.card_erase_of_mem hx]
    exact Finset.card_le_card (sub x)
  intro x hx y hy xy
  have eq : degreeOn G W x = W.card - 1 := by
    have cap := upper x hx
    by_contra short
    have lt := Finset.sum_lt_sum upper ⟨x,hx,by omega⟩
    have const : (∑ _ ∈ W, (W.card-1)) = W.card * (W.card-1) :=
      Finset.sum_const_nat (fun _ _ => rfl)
    rw [twiceEdges,const] at lt
    omega
  have allN : nbr G W x = W.erase x := Finset.eq_of_subset_of_card_le (sub x)
    (by rw [Finset.card_erase_of_mem hx]; exact eq.ge)
  have yn : y ∈ nbr G W x := by rw [allN]; exact Finset.mem_erase.mpr ⟨xy.symm,hy⟩
  exact (Finset.mem_filter.mp yn).2

theorem fullLink (G : Graph n) (H : Finset (Fin n)) (x : Fin n)
    (hx : x ∈ H) (support : Supported G H x)
    (full : degreeOn G H x * (degreeOn G H x - 1) ≤ 2 * G.trianglesAt x) :
    ∀ y ∈ nbr G H x, ∀ z ∈ nbr G H x, y ≠ z → G.adj y z = true := by
  rw [actualLinkEdges G H x hx support] at full
  exact completeOfFull G _ full

#print axioms actualLinkEdges
#print axioms splitHubRank
#print axioms fullLink
end Formal384b.H11Rank
