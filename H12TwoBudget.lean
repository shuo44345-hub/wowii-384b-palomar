module

public import H11RankSupportDec12
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Formal384b.H12Two

/- Arithmetic for the candidate counts. Neither degree upper bound nor
   rank cutoff is assumed without being separately connected to G. -/
def twoCost (s : Bool) (i j k : Nat) :=
  (2-i)*(2-j)*(if s then (4-k).choose 2 else 6-k.choose 2) +
  (i*(2-j)+(2-i)*j)*(if s then 0 else (4-k).choose 2)

def oneCost (s : Bool) (k : Nat) :=
  (8-k).choose 4 + (if s then 0 else k*(8-k).choose 3)

set_option maxHeartbeats 1200000 in
theorem disjointRow : ∀ s : Bool, ∀ i j : Fin 3, ∀ k : Fin 5,
    4 ≤ s.toNat + i.val + j.val + k.val →
    twoCost s i.val j.val k.val ≤
      3 + (if s.toNat + i.val + j.val + k.val = 4 then 4 else 0) := by decide

theorem disjointPort : ∀ j : Fin 3, ∀ k : Fin 6, 2 ≤ j.val + k.val →
    (2-j.val)*(5-k.val).choose 2 ≤ 6 := by decide

theorem sharedRow : ∀ s : Bool, ∀ k : Fin 9, 4 ≤ s.toNat + k.val →
    oneCost s k.val ≤ 5 + (if s.toNat + k.val = 4 then 12 else 0) := by decide

theorem sharedPort : ∀ m : Fin 8, 2 ≤ m.val →
    (7-m.val).choose 3 ≤ 4 + (if 2+m.val = 4 then 12 else 0) := by decide

/-- Actual union bound on a fixed candidate family. Every site must
    be protected by the SAME candidate. -/
theorem chooseOutside {α β : Type} [DecidableEq α] (pool : Finset α) (X : Finset β)
    (bad : β → Finset α)
    (budget : (∑ x ∈ X, (bad x).card) < pool.card) :
    ∃ a ∈ pool, ∀ x ∈ X, a ∉ bad x := by
  by_contra none
  have cover : pool ⊆ X.biUnion bad := by
    intro a ha
    by_contra off
    exact none ⟨a,ha,fun x hx h => off (Finset.mem_biUnion.mpr ⟨x,hx,h⟩)⟩
  exact (not_le_of_gt budget) ((Finset.card_le_card cover).trans Finset.card_biUnion_le)

/-- Count the degree-four surcharge rather than bounding every vertex
    independently by the worst row. -/
theorem charge {α : Type} (X : Finset α) (d cost : α → Nat) (b e : Nat)
    (row : ∀ x ∈ X, cost x ≤ b + (if d x = 4 then e else 0)) :
    (∑ x ∈ X, cost x) ≤ X.card*b + (X.filter (fun x => d x = 4)).card*e := by
  refine (Finset.sum_le_sum row).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  simp

#print axioms Formal384b.H12Two.disjointRow
#print axioms Formal384b.H12Two.sharedRow
#print axioms Formal384b.H12Two.chooseOutside
#print axioms Formal384b.H12Two.charge
end Formal384b.H12Two
