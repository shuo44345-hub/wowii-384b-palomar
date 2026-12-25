module

public import Std

@[expose] public section

/-!
Elementary cardinality parts of the maximum-cut and pinning arguments.
No graph structure or choice of a cut is assumed in this file.
-/

namespace Formal384b

/-- If a free high vertex cannot improve the cut by flipping, then its
opposite-color and permanently retained neighbors give two guards.  Here
`opposite` and `same` are the two colored-neighbor counts. -/
theorem two_guards_of_nonimproving_flip (opposite same neutral : Nat)
    (nonimproving : same ≤ opposite)
    (high : 3 ≤ opposite + same + neutral) :
    2 ≤ opposite + neutral := by
  omega

/-- The same estimate stated in terms of the total degree and the number
of colorful neighbors. -/
theorem two_guards_of_maxcut (d j opposite : Nat)
    (high : 3 ≤ d) (colored_le : j ≤ d)
    (maxcut : j ≤ 2 * opposite) :
    2 ≤ d - j + opposite := by
  omega

/-- The ceiling version of the retained-neighbor bound. -/
theorem two_guards_of_ceil_half (d j opposite : Nat)
    (high : 3 ≤ d) (colored_le : j ≤ d)
    (maxcut : (j + 1) / 2 ≤ opposite) :
    2 ≤ d - j + opposite := by
  omega

/-- A single free point cannot strictly improve the maximum cut.
The two cut cardinalities are written as a common contribution plus
the incident crossing edges before and after the flip. -/
theorem same_le_opposite_of_maximal_flip (outside opposite same : Nat)
    (flip_le : outside + same ≤ outside + opposite) :
    same ≤ opposite := by
  omega

/-- If both color classes are feasible, their larger cardinality is a
lower bound on the maximum feasible size. -/
theorem double_capacity_of_two_colors (c red blue : Nat)
    (red_le : red ≤ c) (blue_le : blue ≤ c) :
    red + blue ≤ 2 * c := by
  omega

/-- A balanced upper bound can be recovered from separate feasible colors,
whether or not their union exhausts the original graph. -/
theorem two_colors_imply_target (q c red blue : Nat)
    (red_le : red ≤ c) (blue_le : blue ≤ c)
    (covered : q ≤ red + blue) :
    q ≤ 2 * c := by
  omega

/-- For an even target, covering all but at most one of its vertices
with two feasible colors is enough. -/
theorem two_colors_imply_even_target (q c red blue : Nat)
    (q_even : q % 2 = 0)
    (red_le : red ≤ c) (blue_le : blue ≤ c)
    (covered : q ≤ red + blue + 1) :
    q ≤ 2 * c := by
  omega

/-- A high-degree coloring with one additional pinned low vertex suffices
when q is even and only two of its triangle-count values may be low-only. -/
theorem even_target_from_one_pinned_low (q h c red blue : Nat)
    (q_even : q % 2 = 0)
    (low_count_overhead : q ≤ h + 2)
    (pinned : h + 1 ≤ red + blue)
    (red_le : red ≤ c) (blue_le : blue ≤ c) :
    q ≤ 2 * c := by
  omega

/-- In a hypothetical counterexample there are just two possible high-vertex counts. -/
theorem critical_high_count (q h c : Nat)
    (misses : 2 * c < q)
    (high_split : h ≤ 2 * c)
    (low_count_overhead : q ≤ h + 2) :
    h + 1 = q ∨ h + 2 = q := by
  omega

/-- An even hypothetical counterexample has the narrower high-vertex count. -/
theorem critical_even_high_count (q h c : Nat)
    (q_even : q % 2 = 0)
    (misses : 2 * c < q)
    (high_split : h ≤ 2 * c)
    (low_count_overhead : q ≤ h + 2) :
    h + 2 = q := by
  omega

/-- The integer target is equivalent to the ceiling-half omission bound. -/
theorem double_capacity_iff_ceil_half (q c : Nat) :
    q ≤ 2 * c ↔ (q + 1) / 2 ≤ c := by
  omega

/-- Integer arithmetic connecting the complement form and the target
form of the conjecture (integer division by two is the floor). -/
theorem floor_bound_iff_omissions (n q gamma : Int) :
    gamma ≤ (2 * n - q) / 2 ↔ q ≤ 2 * (n - gamma) := by
  omega

section FiniteCut

/-- Enumerate all Boolean assignments on a finite ordered carrier. -/
def allTwoColors : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allTwoColors n).flatMap fun t =>
      [Fin.cases false t, Fin.cases true t]

theorem mem_allTwoColors (n : Nat) (color : Fin n → Bool) :
    color ∈ allTwoColors n := by
  induction n with
  | zero =>
      have h : color = Fin.elim0 := funext fun x => Fin.elim0 x
      simp [allTwoColors, h]
  | succ n ih =>
      let tail : Fin n → Bool := fun x => color x.succ
      have h : color = Fin.cases (color 0) tail := by
        funext x
        exact Fin.cases (by simp) (fun j => by simp [tail]) x
      unfold allTwoColors
      apply List.mem_flatMap.mpr
      refine ⟨tail, ih _, ?_⟩
      rw [h]
      cases color 0 <;> simp

/-- The maximum of an objective over an explicitly finite nonempty list
is attained; the result is membership plus its universal comparison. -/
theorem exists_list_argmax {α : Type} (score : α → Nat) (xs : List α)
    (nonempty : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, score y ≤ score x := by
  induction xs with
  | nil =>
      exact False.elim (nonempty rfl)
  | cons a t ih =>
      by_cases ht : t = []
      · subst t
        refine ⟨a, by simp, ?_⟩
        intro y hy
        have ha := List.mem_singleton.mp hy
        simp [ha]
      · obtain ⟨b, hb, hbmax⟩ := ih ht
        by_cases hab : score a ≤ score b
        · refine ⟨b, List.mem_cons_of_mem a hb, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with hy | hy
          · simpa [hy] using hab
          · exact hbmax y hy
        · refine ⟨a, List.mem_cons_self, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with hy | hy
          · simp [hy]
          · exact Nat.le_trans (hbmax y hy) (by omega)

/-- Attainment of the maximum over any feasible family of Boolean
colorings of Fin n.  Pins, if present, may be specified by `allowed`. -/
theorem exists_max_two_colors {n : Nat} (allowed : (Fin n → Bool) → Prop)
    (score : (Fin n → Bool) → Nat) (seed : Fin n → Bool)
    (seed_allowed : allowed seed) :
    ∃ c, allowed c ∧ ∀ b, allowed b → score b ≤ score c := by
  classical
  let xs := (allTwoColors n).filter fun c => decide (allowed c)
  have hseed : seed ∈ xs := List.mem_filter.mpr
    ⟨mem_allTwoColors n seed, decide_eq_true seed_allowed⟩
  have hn : xs ≠ [] := by
    intro h
    simp [h] at hseed
  obtain ⟨c, hc, hmax⟩ := exists_list_argmax score xs hn
  refine ⟨c, of_decide_eq_true (List.mem_filter.mp hc).2, ?_⟩
  intro b hb
  exact hmax b (List.mem_filter.mpr
    ⟨mem_allTwoColors n b, decide_eq_true hb⟩)

/-- When an update toggles precisely the selected cases, the score
change is the number of selected former failures minus selected former
successes.  The statement avoids truncated subtraction. -/
theorem flip_count_identity {α : Type} (xs : List α)
    (before after selected : α → Bool)
    (flip : ∀ x ∈ xs,
      after x = (if selected x then !(before x) else before x)) :
    (xs.filter after).length +
        (xs.filter fun x => selected x && before x).length =
      (xs.filter before).length +
        (xs.filter fun x => selected x && !(before x)).length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
      have ha := flip a List.mem_cons_self
      have ht := ih (fun x hx => flip x (List.mem_cons_of_mem a hx))
      cases hs : selected a <;> cases hb : before a <;>
        simp [hs, hb] at ha <;>
        simp [List.filter_cons, hs, hb, ha] <;> omega

/-- The generic local consequence at a maximizer, independent of the
choice of edge representation. -/
theorem flip_count_nonimproving {α : Type} (xs : List α)
    (before after selected : α → Bool)
    (flip : ∀ x ∈ xs,
      after x = (if selected x then !(before x) else before x))
    (maximal : (xs.filter after).length ≤ (xs.filter before).length) :
    (xs.filter fun x => selected x && !(before x)).length ≤
      (xs.filter fun x => selected x && before x).length := by
  have h := flip_count_identity xs before after selected flip
  omega

end FiniteCut

end Formal384b

