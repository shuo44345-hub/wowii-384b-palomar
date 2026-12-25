module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.List.FinRange

@[expose] public section

/- A binary minimum on the row-major upper triangle. This replaces
   weighted sums by their leading-bit order, without enumerating the orbit.
   Positions incident to anchors 0 and 1 do not enter the comparison. -/
namespace H12LexMinMatrix

abbrev V := Fin 11
abbrev Graph := V → V → Bool
def pull (E : Graph) (σ : Equiv.Perm V) : Graph := fun x y => E (σ x) (σ y)
def stable (color : V → Nat) (σ : Equiv.Perm V) := ∀ z, color (σ z) = color z

private theorem minimum {α : Type} (P : α → Prop) (nonempty : ∃ a, P a)
    (bit : α → Nat → Bool) (n : Nat) :
    ∃ a, P a ∧ ∀ b, P b → ∀ i, i < n → (∀ j, j < i → bit a j = bit b j) →
      bit a i = true → bit b i = true := by
  induction n with
  | zero =>
    obtain ⟨a,ha⟩ := nonempty
    exact ⟨a,ha,fun _ _ i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨a,ha,hmin⟩ := ih
    by_cases better : ∃ b, P b ∧ (∀ j, j < n → bit a j = bit b j) ∧ bit b n = false
    · obtain ⟨c,hc,pre,last⟩ := better
      refine ⟨c,hc,?_⟩
      intro b hb i hi same t
      by_cases lt : i < n
      · exact hmin b hb i lt (fun j hj => (pre j (Nat.lt_trans hj lt)).trans (same j hj))
          ((pre i lt).trans t)
      · have eq : i = n := by omega
        subst i
        simp [last] at t
    · refine ⟨a,ha,?_⟩
      intro b hb i hi same t
      by_cases lt : i < n
      · exact hmin b hb i lt same t
      · have eq : i = n := by omega
        subst i
        cases e : bit b n with
        | true => rfl
        | false => exact False.elim (better ⟨b,hb,same,e⟩)

private def idx (i j : V) := 11*i.val+j.val
private def row (k : Nat) := Fin.ofNat 11 (k/11)
private def col (k : Nat) := Fin.ofNat 11 k
private def code (G : Graph) (k : Nat) :=
  if 2 ≤ row k ∧ row k < col k then G (row k) (col k) else false
private def slot (p x : V) :=
  if p.val < x.val then idx p x else idx x p

private theorem atSlot (G : Graph) (sym : ∀ a b, G a b = G b a)
    (p x : V) (hp : 2 ≤ p) (hx : 2 ≤ x) (ne : x ≠ p) :
    code G (slot p x) = G x p := by
  have atPair (i j : V) (lo : 2 ≤ i) (lt : i < j) : code G (idx i j) = G i j := by
    have a : row (idx i j) = i := by
      apply Fin.ext
      change ((11*i.val + j.val)/11)%11 = i.val
      omega
    have b : col (idx i j) = j := by
      apply Fin.ext
      change (11*i.val+j.val)%11 = j.val
      omega
    simp only [code,a,b,if_pos (And.intro lo lt)]
  unfold slot
  split
  · rename_i h
    exact (atPair p x hp h).trans (sym p x)
  · rename_i h
    exact atPair x p hx (lt_of_le_of_ne (le_of_not_gt (show ¬ p < x from h)) ne)

private theorem early (G : Graph) (sym : ∀ a b, G a b = G b a)
    (p q x : V) (pq : p < q)
    (same : ∀ y : V, 2 ≤ y → y < x → y ≠ p → y ≠ q → G y p = G y q)
    (i j : V) (lo : 2 ≤ i) (ij : i < j) (e : idx i j < slot p x) :
    G i j = G (Equiv.swap p q i) (Equiv.swap p q j) := by
  have cpq : p.val < q.val := pq
  have cij : i.val < j.val := ij
  have h (jp : j = p ∨ j = q) : i < x := by
    change i.val < x.val
    unfold slot idx at e
    rcases jp with rfl | rfl <;> split at e <;> omega
  have hj (ip : i = p ∨ i = q) : j < x := by
    change j.val < x.val
    unfold slot idx at e
    rcases ip with rfl | rfl <;> split at e <;> omega
  by_cases ip : i = p
  · have jx := hj (.inl ip)
    subst i
    rw [Equiv.swap_apply_left]
    by_cases jq : j = q
    · subst j; rw [Equiv.swap_apply_right]; exact sym p q
    · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt ij) jq,sym p j,sym q j]
      exact same j (le_trans lo (le_of_lt ij)) jx (ne_of_gt ij) jq
  by_cases iq : i = q
  · have jx := hj (.inr iq)
    subst i
    have jp : j ≠ p := ne_of_gt (lt_trans pq ij)
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne jp (ne_of_gt ij),sym q j,sym p j]
    exact (same j (le_trans lo (le_of_lt ij)) jx jp (ne_of_gt ij)).symm
  rw [Equiv.swap_apply_of_ne_of_ne ip iq]
  by_cases jp : j = p
  · subst j; rw [Equiv.swap_apply_left]; exact same i lo (h (.inl rfl)) ip iq
  by_cases jq : j = q
  · subst j; rw [Equiv.swap_apply_right]; exact (same i lo (h (.inr rfl)) ip iq).symm
  rw [Equiv.swap_apply_of_ne_of_ne jp jq]

def canonical (G : Graph) (color : V → Nat) :=
  ∀ p q : V, 2 ≤ p → p < q → color p = color q →
    ∀ x : V, 2 ≤ x → x ≠ p → x ≠ q →
    (∀ y : V, 2 ≤ y → y < x → y ≠ p → y ≠ q → G y p = G y q) →
    G x p = true → G x q = true

theorem canonicalRepresentative (E : Graph) (sym : ∀ a b, E a b = E b a)
    (color : V → Nat) :
    ∃ σ : Equiv.Perm V, stable color σ ∧ canonical (pull E σ) color := by
  obtain ⟨σ,hs,hm⟩ := minimum (stable color) ⟨Equiv.refl V,fun _ => rfl⟩
    (fun τ => code (pull E τ)) 121
  refine ⟨σ,hs,?_⟩
  intro p q hp pq colors x hx xp xq same bit
  let τ := (Equiv.swap p q).trans σ
  have ht : stable color τ := by
    intro z
    exact (hs (Equiv.swap p q z)).trans (Equiv.apply_swap_eq_self colors z)
  have hsym (π : Equiv.Perm V) (a b : V) : pull E π a b = pull E π b a :=
    sym (π a) (π b)
  have bound : slot p x < 121 := by unfold slot idx; split <;> omega
  have prefixEq : ∀ k, k < slot p x → code (pull E σ) k = code (pull E τ) k := by
    intro k hk
    unfold code
    split
    · rename_i valid
      have id : idx (row k) (col k) = k := by
        change 11*((k/11)%11) + k%11 = k
        omega
      exact early (pull E σ) (hsym σ) p q x pq same (row k) (col k)
        valid.1 valid.2 (by rw [id]; exact hk)
    · rfl
  have t := hm τ ht (slot p x) bound prefixEq
    ((atSlot (pull E σ) (hsym σ) p x hp hx xp).trans bit)
  have t' : pull E τ x p = true := (atSlot (pull E τ) (hsym τ) p x hp hx xp).symm.trans t
  simpa only [pull,τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne xp xq,
    Equiv.swap_apply_left] using t'

#print axioms H12LexMinMatrix.canonicalRepresentative
end H12LexMinMatrix
