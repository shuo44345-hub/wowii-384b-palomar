module

public import Q13SixWordDec12

@[expose] public section
namespace Formal384b.Q13SixWord
set_option maxHeartbeats 250000
set_option maxRecDepth 8000

theorem bit_stripe (n p : Nat) : (stripe n).testBit p = decide (p < 2^n) := by
  simp [stripe,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

theorem bit_full {p : Nat} (hp : p < 2^18) : full.testBit p = true := by
  rw [full,bit_stripe]
  exact decide_eq_true hp

theorem bit_lit {p : Nat} (hp : p < 2^18) (b : Bool) : (lit b).testBit p = b := by
  cases b <;> simp [lit,bit_full hp]

/-- Every assignment to all cross-edges has a bit position. -/
theorem every_assignment (n : Nat) (f : Nat → Bool) :
    ∃ p < 2^n, ∀ i < n, (col n i).testBit p = f i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨p,hp,bit⟩ := ih
    have shift : (1 <<< n : Nat) = 2^n := by simp [Nat.shiftLeft_eq]
    rw [Nat.pow_succ]
    cases fn : f n with
    | false =>
      refine ⟨p,by omega,?_⟩
      intro i hi
      have below : ¬p ≥ 2^n := by omega
      by_cases h : i = n
      · subst i; simp [col,shift,below,fn]
      · have good := bit i (by omega)
        simp [col,h,shift,below,bit_stripe,hp,good]
    | true =>
      refine ⟨p + 2^n,by omega,?_⟩
      intro i hi
      have above : p + 2^n ≥ 2^n := by omega
      have outside : ¬p + 2^n < 2^n := by omega
      by_cases h : i = n
      · subst i; simp [col,shift,above,bit_stripe,hp,fn]
      · have good := bit i (by omega)
        simp [col,h,shift,above,outside,bit_stripe,good]

def onBit (p x : Nat) : Bool := x.testBit p
theorem bit_ge {p : Nat} (hp : p < 2^18) (L : List Nat) (k : Nat) :
    (ge L k).testBit p = true ↔ k ≤ (L.filter (onBit p)).length := by
  induction L generalizing k with
  | nil => cases k <;> simp [ge,bit_full hp]
  | cons x xs ih =>
    cases k with
    | zero => simp [ge,bit_full hp]
    | succ k =>
      have nonzero : full ≠ 0 := by
        intro e
        have hn := bit_full hp
        simp [e] at hn
      have pred : k.succ - 1 = k := rfl
      by_cases hx : x = 0
      · subst x
        rw [ge,if_neg (Nat.succ_ne_zero k),if_pos rfl,ih]
        simp [onBit]
      by_cases hf : x = full
      · subst x
        rw [ge,if_neg (Nat.succ_ne_zero k),if_neg nonzero,if_pos rfl,pred,ih]
        simp [onBit,bit_full hp]
      rw [ge,if_neg (Nat.succ_ne_zero k),if_neg hx,if_neg hf,pred,
        Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih]
      cases h : x.testBit p <;> simp [onBit,h] <;> omega

theorem bit_join (p : Nat) (L : List Nat) : (join L).testBit p = true ↔
    ∃ x ∈ L, x.testBit p = true := by
  induction L with
  | nil => simp [join]
  | cons x l ih => simp [join,Bool.or_eq_true,ih]

theorem bit_meet {p : Nat} (hp : p < 2^18) (L : List Nat) :
    (meet L).testBit p = true ↔ ∀ x ∈ L, x.testBit p = true := by
  induction L with
  | nil => simp [meet,bit_full hp]
  | cons x l ih => simp [meet,Bool.and_eq_true,ih]

def rank (J : Rel) (p i : Nat) := ((tris J i).filter (onBit p)).length
def Capacity (J : Rel) (p : Nat) : Prop :=
  ∀ k < 6, ((List.range 11).filter (fun i => decide (rank J p i ≤ k+1))).length ≤ k

theorem length_map {α : Type} (L : List α) (f : α → Nat) (b : α → Bool)
    (p : Nat) (eq : ∀ x ∈ L, (f x).testBit p = b x) :
    ((L.map f).filter (onBit p)).length = (L.filter b).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))
    have first := eq x (by simp)
    simp only [List.map_cons,List.filter_cons,show onBit p (f x) = b x from first]
    split <;> simp [tail]

theorem bit_reject {J : Rel} {p : Nat} (hp : p < 2^18) (cap : Capacity J p) :
    (rejects J).testBit p ≠ true := by
  intro h
  obtain ⟨x,hx,live⟩ := (bit_join _ _).mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  have low := (bit_ge hp _ _).mp live
  have equal (i : Nat) (_ : i ∈ List.range 11) :
      (full ^^^ ge (tris J i) (k+2)).testBit p = decide (rank J p i ≤ k+1) := by
    rw [Nat.testBit_xor,bit_full hp]
    have iffG := bit_ge hp (tris J i) (k+2)
    change _ ↔ k+2 ≤ rank J p i at iffG
    cases h : (ge (tris J i) (k+2)).testBit p <;> rw [h] at iffG <;>
      simp at iffG ⊢ <;> omega
  rw [length_map _ _ _ p equal] at low
  exact (Nat.not_succ_le_self _) (Nat.le_trans low (cap k (List.mem_range.mp hk)))

theorem checked {g h t p : Nat} (hp : p < 2^18)
    (cap : Capacity (adj g h t) p) (ok : check g h t = true) :
    ∃ T ∈ pool, ∀ i < 9, (pays (adj g h t) T i).testBit p = true := by
  let J := adj g h t
  have hit : winners J ||| rejects J = full := eq_of_beq ok
  have b := congrArg (fun z : Nat => z.testBit p) hit
  change (winners J ||| rejects J).testBit p = full.testBit p at b
  rw [Nat.testBit_or,bit_full hp,Bool.or_eq_true] at b
  obtain ⟨x,hx,live⟩ := (bit_join _ _).mp (b.resolve_right (bit_reject hp cap))
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hx
  refine ⟨T,hT,?_⟩
  intro i hi
  exact (bit_meet hp _).mp live _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

#print axioms every_assignment
#print axioms checked
end Formal384b.Q13SixWord
