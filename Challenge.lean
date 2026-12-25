/-
Definitions and theorem header adapted from Formal Conjectures
(https://github.com/google-deepmind/formal-conjectures/tree/d688c5f4847c89d25c2415fbc05ba7e3eab68222).
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; see LICENSE and THIRD_PARTY_NOTICES.md.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Written on the Wall II, Conjecture 384b

Let G be a finite connected simple graph with n > 2 vertices. If q is the
number of distinct values of its vertex triangle counts (counting zero if
it occurs), then its 2-domination number is at most floor(n - q/2).
A 2-dominating set has at least two distinct neighbours in the set for every
vertex outside the set. No condition is imposed on vertices in the set.

The three definitions below are the corresponding definitions from the
pinned Formal Conjectures source, reproduced here to make the Challenge
independently auditable with a Mathlib-only import closure.
The deliberate theorem hole is filled by H384UpstreamFinishDec12 in the
separately built solution environment.
-/

namespace SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of three-element cliques containing vertex v. -/
noncomputable def numTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

/-- A set D is k-dominating when each vertex outside it has at least k neighbours in it. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The minimum cardinality of a k-dominating set. The entire vertex set is a candidate. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture384b
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- WOWII 384b, with the same hypotheses and conclusion as Formal Conjectures. -/
theorem conjecture384b (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture384b
