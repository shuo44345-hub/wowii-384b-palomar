module

public import Formal384b.Definitions

@[expose] public section

namespace Formal384b

def Graph.neighbors (G : Graph n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (G.adj v)

theorem Graph.degree_eq_neighbors_length (G : Graph n) (v : Fin n) :
    G.degree v = (G.neighbors v).length := rfl

def Graph.high (G : Graph n) : VertexSet n :=
  fun v => decide (3 ≤ G.degree v)

def Graph.highCount (G : Graph n) : Nat := cardinal G.high

def triangular : Nat → Nat
  | 0 => 0
  | k + 1 => triangular k + k

theorem two_mul_triangular (d : Nat) : 2 * triangular d = d * (d - 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have sq : d * d = d * (d - 1) + d := by
      cases d with
      | zero => rfl
      | succ k => simp only [Nat.succ_sub_one, Nat.mul_succ]
    simp only [triangular, Nat.mul_add, ih, Nat.succ_sub_one, Nat.succ_mul]
    omega

def pairCount {α : Type} (edge : α → α → Bool) (l : List α) : Nat :=
  (l.flatMap fun x => l.filter (edge x)).length

private theorem flatMap_ite_filter {α β : Type} (p : α → Bool) (f : α → List β)
    (l : List α) :
    (l.flatMap fun x => if p x then f x else []) = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons, h, ih]

theorem Graph.trianglesAt_eq_neighborPairs (G : Graph n) (v : Fin n) :
    G.trianglesAt v =
      pairCount (fun x y : Fin n => decide (x.val < y.val) && G.adj x y) (G.neighbors v) := by
  unfold Graph.trianglesAt Graph.neighbors pairCount
  rw [← flatMap_ite_filter]
  congr 1
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro x hx
  cases h : G.adj v x <;> simp [List.filter_filter, h, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

private theorem length_flatMap_filter_cons {α : Type} (r : α → α → Bool)
    (x : α) (u l : List α) :
    (u.flatMap fun y => (x :: l).filter (r y)).length =
      (u.filter fun y => r y x).length + (u.flatMap fun y => l.filter (r y)).length := by
  induction u with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.filter_cons] at ih
    cases h : r y x <;> simp only [List.flatMap_cons, List.filter_cons, h, if_true, if_false, Bool.false_eq_true, List.length_append, List.length_cons] <;> omega

private theorem oriented_incident_bound {α : Type} (r : α → α → Bool)
    (asym : ∀ x y, r x y = true → r y x = false) (x : α) (l : List α) :
    (l.filter (r x)).length + (l.filter fun y => r y x).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : r x a
    · cases h' : r a x <;> simp [List.filter, h, h'] <;> omega
    · have h' := asym x a h
      simp [List.filter, h, h']
      omega

theorem pairCount_le_triangular {α : Type} (r : α → α → Bool)
    (asym : ∀ x y, r x y = true → r y x = false) (l : List α) :
    pairCount r l ≤ triangular l.length := by
  induction l with
  | nil => simp [pairCount, triangular]
  | cons x xs ih =>
    have hxx : r x x = false := by
      cases h : r x x
      · rfl
      · simpa [h] using (asym x x h)
    have hsplit := length_flatMap_filter_cons r x xs xs
    have hneigh := oriented_incident_bound r asym x xs
    simp only [pairCount, List.flatMap_cons, List.filter_cons, hxx, Bool.false_eq_true, if_false, List.length_append, List.length_cons, triangular, hsplit] at *
    omega

theorem Graph.trianglesAt_le_triangular_degree (G : Graph n) (v : Fin n) :
    G.trianglesAt v ≤ triangular (G.degree v) := by
  rw [Graph.trianglesAt_eq_neighborPairs]
  apply pairCount_le_triangular
  intro x y hx
  have lt : x.val < y.val := by simpa using (Bool.and_eq_true_iff.mp hx).1
  have hn : ¬ y.val < x.val := by omega
  simp [hn]

theorem Graph.two_mul_trianglesAt_le_degree_product (G : Graph n) (v : Fin n) :
    2 * G.trianglesAt v ≤ G.degree v * (G.degree v - 1) := by
  rw [← two_mul_triangular]
  exact Nat.mul_le_mul_left 2 (G.trianglesAt_le_triangular_degree v)

theorem Graph.trianglesAt_le_one_of_degree_le_two (G : Graph n) (v : Fin n)
    (hd : G.degree v ≤ 2) : G.trianglesAt v ≤ 1 := by
  have h := G.trianglesAt_le_triangular_degree v
  have hdeg : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 := by omega
  rcases hdeg with hz | ho | ht <;> simp_all [triangular] <;> omega

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α]
    (l r : List α) (hl : l.Nodup) (hs : ∀ x, x ∈ l → x ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hnod⟩ := List.nodup_cons.mp hl
    have hr : x ∈ r := hs x (List.mem_cons_self ..)
    have subTail : ∀ y, y ∈ l → y ∈ r.erase x := by
      intro y hy
      have hit : y ∈ r := hs y (List.mem_cons_of_mem x hy)
      have ne : y ≠ x := by
        intro he
        exact hx (he ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr hit
    have hh := ih (r.erase x) hnod subTail
    simp [List.length_erase_of_mem hr] at hh
    have hn : 0 < r.length := List.length_pos_of_mem hr
    simp
    omega

theorem Graph.triangleValueCount_le_highCount_add_two (G : Graph n) :
    triangleValueCount G ≤ G.highCount + 2 := by
  let all := (List.finRange n).map G.trianglesAt
  let highs := ((List.finRange n).filter G.high).map G.trianglesAt
  have hh : (distinctValues all).length ≤ (highs ++ [0, 1]).length := by
    apply length_le_of_nodup_subset _ _ (distinctValues_nodup all)
    intro t ht
    have hit := (mem_distinctValues t all).mp ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hit
    have hv' : v ∈ List.finRange n := hv
    by_cases dh : 3 ≤ G.degree v
    · apply List.mem_append_left
      apply List.mem_map_of_mem
      simp [Graph.high, dh, hv]
    · have hd : G.degree v ≤ 2 := by omega
      have hb := G.trianglesAt_le_one_of_degree_le_two v hd
      have hv2 : G.trianglesAt v = 0 ∨ G.trianglesAt v = 1 := by omega
      apply List.mem_append_right
      simpa using hv2
  simpa [triangleValueCount, Graph.highCount, cardinal, all, highs] using hh

end Formal384b
