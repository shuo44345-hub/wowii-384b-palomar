module

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Degrees
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Formal384b.Definitions

@[expose] public section

/-!
# Bridge to the proposed Formal Conjectures statement

Toolchain: Lean v4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The two FormalConjecturesForMathlib files are from PR #9281 head
d688c5f4847c89d25c2415fbc05ba7e3eab68222.
Do not import GraphConjecture384b.lean: that file contains a placeholder.

The definitions and equivalences below establish the endpoint's interpretation.
They do not assert the conjecture without its yet-to-be-proved graph witness.
-/

namespace Formal384b.Upstream

open SimpleGraph

universe u

/-- The exact universal claim in the proposed upstream declaration, with
    its type universe left arbitrary. It is a definition, not an assumption. -/
def CandidateStatement : Prop :=
  ∀ {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj], G.Connected → 2 < Fintype.card α →
      let T := Finset.univ.image (numTrianglesAtVertex G)
      (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋

/-- Same exact finite set of values used by the proposed declaration. -/
noncomputable def triangleSpectrum {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : Finset ℕ :=
  Finset.univ.image (numTrianglesAtVertex G)

theorem triangleSpectrum_card_le {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    (triangleSpectrum G).card ≤ Fintype.card α := by
  simpa [triangleSpectrum] using
    (Finset.card_image_le : (Finset.univ.image (numTrianglesAtVertex G)).card ≤
      (Finset.univ : Finset α).card)

/-- On genuine graph parameters, the paper's natural-number inequality and
the proposed upstream floor inequality are exactly equal in strength. -/
theorem cast_le_floor_iff (n q k : ℕ) (hq : q ≤ n) :
    (k : ℤ) ≤ ⌊(n : ℝ) - (q : ℝ) / 2⌋ ↔ k ≤ n - (q + 1) / 2 := by
  rw [Int.le_floor]
  have hreal : (((k : ℤ) : ℝ) ≤ (n : ℝ) - (q : ℝ) / 2) ↔
      ((2 * k + q : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast
    constructor <;> intro h <;> linarith
  rw [hreal, Nat.cast_le]
  omega

/-- Omission expressed as two distinct retained graph neighbors. -/
def Omittable {α : Type u} (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧ y ∉ S ∧ z ∉ S

theorem omittable_iff_kDominating_compl {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Omittable G S ↔ G.IsKDominating 2 Sᶜ := by
  constructor
  · intro h x hx
    obtain ⟨y, z, hne, hxy, hxz, hy, hz⟩ := h x (by simpa using hx)
    exact Finset.one_lt_card.mpr ⟨y, by simp [hy, hxy], z, by simp [hz, hxz], hne⟩
  · intro h x hx
    obtain ⟨y, hy, z, hz, hne⟩ :=
      Finset.one_lt_card.mp (h x (by simpa using hx))
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    exact ⟨y, z, hne, hy'.2, hz'.2, by simpa using hy'.1, by simpa using hz'.1⟩

theorem exists_attaining_kDominationNumber {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    ∃ D : Finset α, G.IsKDominating k D ∧ D.card = G.kDominationNumber k := by
  have hne : {n : ℕ | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}.Nonempty := by
    exact ⟨_, Finset.univ, by simp [SimpleGraph.IsKDominating], rfl⟩
  exact Nat.sInf_mem hne

/-- Exact witness criterion for the actual proposed graph inequality.
It holds graph by graph and does not use connectivity or the lower bound on n. -/
theorem proposed_bound_iff_omittable {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    ((G.kDominationNumber 2 : ℤ) ≤
      ⌊(Fintype.card α : ℝ) - (triangleSpectrum G).card / 2⌋) ↔
        ∃ S : Finset α, Omittable G S ∧ (triangleSpectrum G).card ≤ 2 * S.card := by
  rw [cast_le_floor_iff _ _ _ (triangleSpectrum_card_le G)]
  have hq := triangleSpectrum_card_le G
  constructor
  · intro hn
    obtain ⟨D, hD, hcard⟩ := exists_attaining_kDominationNumber G 2
    refine ⟨Dᶜ, (omittable_iff_kDominating_compl G Dᶜ).mpr (by simpa using hD), ?_⟩
    have hc : (Dᶜ : Finset α).card = Fintype.card α - D.card := Finset.card_compl D
    omega
  · rintro ⟨S, hS, hs⟩
    have hD := (omittable_iff_kDominating_compl G S).mp hS
    have hmin := G.kDominationNumber_le_of_isKDominating hD
    have hc : (Sᶜ : Finset α).card = Fintype.card α - S.card := Finset.card_compl S
    have hbounded : S.card ≤ Fintype.card α := Finset.card_le_univ _
    omega

end Formal384b.Upstream
