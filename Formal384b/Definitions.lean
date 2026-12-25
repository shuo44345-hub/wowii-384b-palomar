module

public import Std
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Finite labelled foundation for the exact WOWII #384b statement.
    This file asserts no combinatorial result still under development. -/

namespace Formal384b

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

abbrev VertexSet (n : Nat) := Fin n → Bool

inductive Reach (G : Graph n) : Fin n → Fin n → Prop
  | refl (v) : Reach G v v
  | step {u v w} (path : Reach G u v) (edge : G.adj v w = true) : Reach G u w

def Connected (G : Graph n) : Prop := ∀ u v, Reach G u v

def cardinal (S : VertexSet n) : Nat :=
  ((List.finRange n).filter S).length

/-- The number of vertices adjacent to u, with each neighbor counted once. -/
def Graph.degree (G : Graph n) (u : Fin n) : Nat :=
  cardinal (G.adj u)

def complement (S : VertexSet n) : VertexSet n := fun v => !(S v)

theorem length_filter_compl {α : Type} (test : α → Bool) (l : List α) :
    (l.filter test).length + (l.filter (fun a => !(test a))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : test a <;> simp [List.filter, h] <;> omega

theorem cardinal_complement (S : VertexSet n) :
    cardinal S + cardinal (complement S) = n := by
  unfold cardinal complement
  simpa using length_filter_compl S (List.finRange n)

def Omittable (G : Graph n) (S : VertexSet n) : Prop :=
  ∀ u, S u = true →
    ∃ v w, v ≠ w ∧ G.adj u v = true ∧ G.adj u w = true ∧
      S v = false ∧ S w = false

def TwoDominating (G : Graph n) (D : VertexSet n) : Prop :=
  ∀ u, D u = false →
    ∃ v w, v ≠ w ∧ G.adj u v = true ∧ G.adj u w = true ∧
      D v = true ∧ D w = true

theorem omittable_complement_iff (G : Graph n) (S : VertexSet n) :
    Omittable G S ↔ TwoDominating G (complement S) := by
  unfold Omittable TwoDominating complement
  simp

theorem twoDominating_complement_iff (G : Graph n) (D : VertexSet n) :
    TwoDominating G D ↔ Omittable G (complement D) := by
  unfold Omittable TwoDominating complement
  simp

def Graph.trianglesAt (G : Graph n) (v : Fin n) : Nat :=
  ((List.finRange n).flatMap fun x =>
    (List.finRange n).filter fun y =>
      decide (x.val < y.val) && G.adj v x && G.adj v y && G.adj x y).length

def distinctValues : List Nat → List Nat
  | [] => []
  | a :: l =>
    let r := distinctValues l
    if r.contains a then r else a :: r

theorem length_distinctValues_le (l : List Nat) :
    (distinctValues l).length ≤ l.length := by
  induction l with
  | nil => simp [distinctValues]
  | cons a l ih =>
    simp only [distinctValues]
    split <;> simp_all <;> omega

theorem mem_distinctValues (a : Nat) (l : List Nat) :
    a ∈ distinctValues l ↔ a ∈ l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [distinctValues]
    split
    · rename_i h
      have hx : x ∈ distinctValues l := by
        simpa using h
      have hxl : x ∈ l := (ih x).mp hx
      rw [ih a, List.mem_cons]
      constructor
      · exact Or.inr
      · intro hh
        rcases hh with he | ha
        · simpa [he] using hxl
        · exact ha
    · simp [ih]

theorem distinctValues_nodup (l : List Nat) :
    (distinctValues l).Nodup := by
  induction l with
  | nil => simp [distinctValues]
  | cons x l ih =>
    simp only [distinctValues]
    split
    · exact ih
    · rename_i h
      have hx : x ∉ distinctValues l := by
        simpa using h
      exact List.nodup_cons.mpr ⟨hx, ih⟩

def triangleValueCount (G : Graph n) : Nat :=
  (distinctValues ((List.finRange n).map G.trianglesAt)).length

theorem triangleValueCount_le (G : Graph n) :
    triangleValueCount G ≤ n := by
  unfold triangleValueCount
  simpa using length_distinctValues_le ((List.finRange n).map G.trianglesAt)

def IsGammaTwo (G : Graph n) (k : Nat) : Prop :=
  (∃ D, TwoDominating G D ∧ cardinal D = k) ∧
    ∀ D, TwoDominating G D → k ≤ cardinal D

private theorem exists_least_up_to (P : Nat → Prop) (b : Nat)
    (hb : ∃ k, k ≤ b ∧ P k) :
    ∃ k, P k ∧ ∀ l, P l → k ≤ l := by
  classical
  induction b with
  | zero =>
    obtain ⟨k, hk, hp⟩ := hb
    obtain rfl : k = 0 := by omega
    exact ⟨0, hp, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    by_cases hs : ∃ k, k ≤ b ∧ P k
    · exact ih hs
    · obtain ⟨k, hk, hp⟩ := hb
      have hlarge : ∀ l, P l → b < l := by
        intro l hl
        by_cases h : l ≤ b
        · exact False.elim (hs ⟨l, h, hl⟩)
        · omega
      exact ⟨k, hp, fun l hl => by have := hlarge l hl; omega⟩

theorem exists_gammaTwo (G : Graph n) : ∃ k, IsGammaTwo G k := by
  let D : VertexSet n := fun _ => true
  have hD : TwoDominating G D := by
    intro u hu
    simp [D] at hu
  have hcard : cardinal D = n := by
    unfold cardinal
    calc
      _ = (List.finRange n).length := List.length_filter_eq_length_iff.mpr (by simp [D])
      _ = n := List.length_finRange
  obtain ⟨k, hk, least⟩ :=
    exists_least_up_to (fun t => ∃ D, TwoDominating G D ∧ cardinal D = t) n
      ⟨n, Nat.le_refl n, D, hD, hcard⟩
  exact ⟨k, hk, fun D hD => least (cardinal D) ⟨D, hD, rfl⟩⟩

noncomputable def gammaTwo (G : Graph n) : Nat := Classical.choose (exists_gammaTwo G)

theorem gammaTwo_spec (G : Graph n) : IsGammaTwo G (gammaTwo G) :=
  Classical.choose_spec (exists_gammaTwo G)

/-- The maximum simultaneous omission size, expressed as n minus gammaTwo. -/
noncomputable def Graph.maxOmissions (G : Graph n) : Nat := n - gammaTwo G

theorem omittable_card_le_maxOmissions (G : Graph n) (S : VertexSet n)
    (hs : Omittable G S) : cardinal S ≤ G.maxOmissions := by
  have hsum := cardinal_complement S
  have hleast := (gammaTwo_spec G).2 (complement S) ((omittable_complement_iff G S).mp hs)
  unfold Graph.maxOmissions
  omega

theorem maxOmissions_achieved (G : Graph n) :
    ∃ S, Omittable G S ∧ cardinal S = G.maxOmissions := by
  obtain ⟨D, hd, hk⟩ := (gammaTwo_spec G).1
  have hsum := cardinal_complement D
  refine ⟨complement D, (twoDominating_complement_iff G D).mp hd, ?_⟩
  unfold Graph.maxOmissions
  omega

/-- Exact labelled finite formulation: floor(n - q/2) = n - ceil(q/2).
    Defined as a proposition, not asserted as a theorem in this file. -/
def Conjecture384b : Prop :=
  ∀ n, 2 < n → ∀ G : Graph n, Connected G →
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2

theorem target_iff_omittable (G : Graph n) :
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 ↔
      ∃ S, Omittable G S ∧ triangleValueCount G ≤ 2 * cardinal S := by
  have hq := triangleValueCount_le G
  obtain ⟨⟨D, hD, hmin⟩, hleast⟩ := gammaTwo_spec G
  constructor
  · intro hg
    have h := cardinal_complement D
    exact ⟨complement D, (twoDominating_complement_iff G D).mp hD, by omega⟩
  · rintro ⟨S, hS, hs⟩
    have h := cardinal_complement S
    have hb := hleast (complement S) ((omittable_complement_iff G S).mp hS)
    omega

theorem target_iff_maxOmissions (G : Graph n) :
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 ↔
      triangleValueCount G ≤ 2 * G.maxOmissions := by
  rw [target_iff_omittable]
  constructor
  · rintro ⟨S, hs, hq⟩
    have h := omittable_card_le_maxOmissions G S hs
    omega
  · intro h
    obtain ⟨S, hs, hc⟩ := maxOmissions_achieved G
    exact ⟨S, hs, by omega⟩

end Formal384b
