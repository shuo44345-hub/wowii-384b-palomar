module

public import Std.Tactic.BVDecide.LRAT.Checker

@[expose] public section

/- Bridge to the existing official kernel soundness theorem; this module
   does NOT run any profile or claim any existing trace is accepted.
   Signed input uses (isPositive, oneBasedDIMACSId). Std CNF Nat uses
   (zeroBasedVariable, isPositive): its LRAT converter increments indices. -/
namespace H12OfficialLRAT
open Std.Sat
abbrev Signed := Bool × Nat
abbrev Formula := List (List Signed)
def truth (v : Nat → Bool) (l : Signed) := if l.1 then v l.2 else !(v l.2)
def sat (v : Nat → Bool) (c : List Signed) := ∃ l ∈ c, truth v l = true
def fullSat (f : Formula) (v : Nat → Bool) := ∀ c ∈ f, sat v c
def toClause (c : List Signed) : CNF.Clause Nat := CNF.Clause.ofLiterals (c.map (fun l => (l.2-1,l.1)))
def toStd (f : Formula) : CNF Nat := ⟨(f.map toClause).toArray⟩

private theorem rowTrue (c : List Signed) (v : Nat → Bool)
    (pos : ∀ l ∈ c, 0 < l.2) (holds : sat v c) :
    (toClause c).eval (fun i => v (i+1)) = true := by
  obtain ⟨⟨sign,k⟩,mem,yes⟩ := holds
  have kp := pos (sign,k) mem
  change 0 < k at kp
  have sub : k-1+1 = k := by omega
  rw [← CNF.Clause.sat_def]
  apply CNF.Clause.sat_of_mem_of_eq (lit := (k-1, sign))
  · rw [← CNF.Clause.mem_literals_iff, toClause, CNF.Clause.literals_ofLiterals]
    exact List.mem_map.mpr ⟨(sign,k),mem,rfl⟩
  · change v (k-1+1) = sign
    rw [sub]
    cases sign <;> cases e : v k <;> simp_all [truth]

theorem evalTrueOfFull (f : Formula) (v : Nat → Bool)
    (pos : ∀ c ∈ f, ∀ l ∈ c, 0 < l.2) (holds : fullSat f v) :
    (toStd f).eval (fun i => v (i+1)) = true := by
  rw [CNF.eval]
  change (f.map toClause).toArray.all _ = true
  rw [List.all_toArray,List.all_eq_true]
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact rowTrue a v (pos a ha) (holds a ha)

/-- Conditional once per profile, never trusts an executable's UNSAT
    text or the checksum. The check proof must be for this exact cnf. -/
theorem rejectOfKernelCheck (f : Formula)
    (trace : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (pos : ∀ c ∈ f, ∀ l ∈ c, 0 < l.2)
    (checked : Std.Tactic.BVDecide.LRAT.check trace (toStd f) = true) :
    ∀ v, ¬ fullSat f v := by
  intro v model
  have no := Std.Tactic.BVDecide.LRAT.check_sound trace (toStd f) checked
  have bad := no (fun i => v (i+1))
  have yes := evalTrueOfFull f v pos model
  rw [bad] at yes
  contradiction

#print axioms H12OfficialLRAT.rejectOfKernelCheck
end H12OfficialLRAT
