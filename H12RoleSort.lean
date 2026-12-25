module

public import H12Canonical1026Orbit
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace H12RoleSort
open H12Profile1026Emitter (V vs nbr)
open H12LexMinMatrix (pull Graph)

/- Two singleton anchors and the four ordinary roles A, B, C, Z. -/
abbrev Color := Fin 6
def role (x : V) (a b : Bool) : Color :=
  if x = 0 then 0 else if x = 1 then 1 else
    if a then (if b then 4 else 2) else (if b then 3 else 5)
def actual (E : Graph) (x : V) := role x (E 0 x) (E 1 x)
def counts (c : V → Color) (j : Color) := Fintype.card {x : V // c x = j}
def side0 (j : Color) := decide (j = 1 ∨ j = 2 ∨ j = 4)
def side1 (j : Color) := decide (j = 0 ∨ j = 3 ∨ j = 4)

theorem sortByCounts (E : Graph) (sym : ∀ a b, E a b = E b a)
    (loop : ∀ x, E x x = false) (adj : E 0 1 = true)
    (plan : V → Color) (p0 : plan 0 = 0) (p1 : plan 1 = 1)
    (eq : ∀ j, counts (actual E) j = counts plan j) :
    ∃ σ : Equiv.Perm V, σ 0 = 0 ∧ σ 1 = 1 ∧
      (pull E σ 0 = fun x => side0 (plan x)) ∧
      (pull E σ 1 = fun x => side1 (plan x)) := by
  let f (j : Color) : {x : V // plan x = j} ≃ {x : V // actual E x = j} :=
    Fintype.equivOfCardEq (eq j).symm
  let σ : Equiv.Perm V := Equiv.ofFiberEquiv f
  have map (x : V) : actual E (σ x) = plan x := Equiv.ofFiberEquiv_map f x
  have fix : ∀ x : V, ∀ a b : Bool, (role x a b = 0 → x = 0) ∧
      (role x a b = 1 → x = 1) := by decide
  have f0 : σ 0 = 0 := (fix _ (E 0 (σ 0)) (E 1 (σ 0))).1 ((map 0).trans p0)
  have f1 : σ 1 = 1 := (fix _ (E 0 (σ 1)) (E 1 (σ 1))).2 ((map 1).trans p1)
  have truth : ∀ x : V, ∀ a b : Bool, (x = 0 → a = false ∧ b = true) →
      (x = 1 → a = true ∧ b = false) →
      a = side0 (role x a b) ∧ b = side1 (role x a b) := by decide
  have recover (y : V) : E 0 y = side0 (actual E y) ∧ E 1 y = side1 (actual E y) := by
    apply truth
    · intro h
      subst y
      exact ⟨loop 0,(sym 1 0).trans adj⟩
    · intro h
      subst y
      exact ⟨adj,loop 1⟩
  refine ⟨σ,f0,f1,?_,?_⟩
  · funext x
    change E (σ 0) (σ x) = side0 (plan x)
    rw [f0,(recover (σ x)).1,map]
  · funext x
    change E (σ 1) (σ x) = side1 (plan x)
    rw [f1,(recover (σ x)).2,map]

def plan1026 (x : V) : Color :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 2 else
  if x.val < 5 then 4 else 5
def sizes1026 (c : Color) : Nat :=
  if c = 3 then 0 else if c = 4 then 2 else if c = 5 then 6 else 1

theorem sort1026 (E : Graph) (sym : ∀ a b, E a b = E b a)
    (loop : ∀ x, E x x = false) (adj : E 0 1 = true)
    (profile : ∀ j, counts (actual E) j = sizes1026 j) :
    ∃ σ : Equiv.Perm V, σ 0 = 0 ∧ σ 1 = 1 ∧ nbr (pull E σ) 0 = [1,2,3,4] ∧
      nbr (pull E σ) 1 = [0,3,4] := by
  have check : ∀ j, counts plan1026 j = sizes1026 j := by decide
  obtain ⟨σ,f0,f1,a,b⟩ := sortByCounts E sym loop adj plan1026 rfl rfl
    (fun j => (profile j).trans (check j).symm)
  refine ⟨σ,f0,f1,?_,?_⟩
  · unfold nbr
    rw [a]
    decide
  · unfold nbr
    rw [b]
    decide

#print axioms H12RoleSort.sortByCounts
#print axioms H12RoleSort.sort1026
end H12RoleSort
