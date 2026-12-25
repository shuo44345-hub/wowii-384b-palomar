module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace H12PhysicalFiveLift

abbrev V := Fin 11
abbrev Side := V → Bool

/-- Pin the two SELECTED REAL vertices in the literal 0,1 positions used
by the generated clauses; no hand-supplied roster or ordering premise. -/
theorem pinnedEnumeration {n : Nat} (A : Finset (Fin n)) (card : A.card = 11)
    (a b : Fin n) (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b) :
    ∃ r : V ↪ Fin n, r 0 = a ∧ r 1 = b ∧
      (∀ x, x ∈ A ↔ ∃ i, r i = x) := by
  classical
  let aa : {x // x ∈ A} := ⟨a,ha⟩
  let bb : {x // x ∈ A} := ⟨b,hb⟩
  have sc : Fintype.card {x // x ∈ A} = 11 := by simpa using card
  let base : V ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq sc).symm
  let f := base.trans (Equiv.swap (base 0) aa)
  have zero : f 0 = aa := by simp [f]
  have one : f 1 ≠ aa := by
    intro same
    have falseEq : (1 : V) = 0 := f.injective (same.trans zero.symm)
    exact (by decide : (1 : V) ≠ 0) falseEq
  have distinct : aa ≠ bb := fun eq => ab (congrArg Subtype.val eq)
  let g := f.trans (Equiv.swap (f 1) bb)
  have gzero : g 0 = aa := by
    change Equiv.swap (f 1) bb (f 0) = aa
    rw [zero]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm one) distinct
  have gone : g 1 = bb := by simp [g]
  let r : V ↪ Fin n := ⟨fun i => (g i).val, fun _ _ eq => g.injective (Subtype.ext eq)⟩
  refine ⟨r,congrArg Subtype.val gzero,congrArg Subtype.val gone,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := g.surjective (⟨x,hx⟩ : {x // x ∈ A})
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (g i).property

/-- Definitionally the finite checker interface's FiveKeep on the
    actual pullback of adj along r. In particular the two guards are
    different, literal retained labels, not hypothetical counts. -/
def KeeperBits {n : Nat} (adj : Fin n → Fin n → Bool) (r : V ↪ Fin n) :=
  ∃ d : Side, ((((List.finRange 11).filter d).length = 5) ∧
    (d 0 = true ∨ d 1 = true)) ∧ ∀ x : V, d x = false →
      ∃ y z : V, y < z ∧ d y = true ∧ d z = true ∧
        adj (r x) (r y) = true ∧ adj (r x) (r z) = true

theorem actualFive {n : Nat} (adj : Fin n → Fin n → Bool) (A : Finset (Fin n))
    (r : V ↪ Fin n) (all : ∀ x, x ∈ A ↔ ∃ i, r i = x)
    (keep : KeeperBits adj r) :
    ∃ D : Finset (Fin n), D.card = 5 ∧ D ⊆ A ∧ (r 0 ∈ D ∨ r 1 ∈ D) ∧
      ∀ x ∈ A, x ∉ D → ∃ y ∈ D, ∃ z ∈ D,
        y ≠ z ∧ adj x y = true ∧ adj x z = true := by
  classical
  obtain ⟨d,⟨five,anchor⟩,guards⟩ := keep
  let l := (List.finRange 11).filter d
  let I := l.toFinset
  let D := I.map r
  have nd : l.Nodup := List.filter_sublist.nodup (List.nodup_finRange 11)
  have ic : I.card = 5 := (List.toFinset_card_of_nodup nd).trans five
  have dc : D.card = 5 := (Finset.card_map r).trans ic
  have bits : ∀ i, r i ∈ D ↔ d i = true := by
    intro i
    change r i ∈ I.map r ↔ d i = true
    rw [Finset.mem_map']
    simp [I,l]
  refine ⟨D,dc,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
    exact (all x).mpr ⟨i,hi⟩
  · exact anchor.elim (fun h => Or.inl ((bits 0).mpr h))
        (fun h => Or.inr ((bits 1).mpr h))
  · intro x hx omitted
    obtain ⟨i,rfl⟩ := (all x).mp hx
    have noBit : d i = false := by
      cases bit : d i with
      | false => rfl
      | true => exact False.elim (omitted ((bits i).mpr bit))
    obtain ⟨y,z,yz,dy,dz,xy,xz⟩ := guards i noBit
    exact ⟨r y,(bits y).mpr dy,r z,(bits z).mpr dz,
      fun eq => (ne_of_lt yz) (r.injective eq),xy,xz⟩

#print axioms H12PhysicalFiveLift.pinnedEnumeration
#print axioms H12PhysicalFiveLift.actualFive
end H12PhysicalFiveLift
