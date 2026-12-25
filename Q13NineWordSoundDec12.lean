module

public import Q13NineWordCapacityDec12

@[expose] public section

namespace Formal384b.Q13NineWord
open Q13SixWord (Rel Tri stripe bit_stripe bit_join)
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
variable {p : Nat} {J : Rel} {R W : Nat → Bool}

theorem sound (hp : p < 2^18) (law : Budget J p R W) (t : Ticket)
    {A B C D : List Nat}
    (yes : ∀ i ∈ A, R i = true) (no : ∀ i ∈ B, R i = false)
    (bonus : ∀ i ∈ C, W i = true) (zero : ∀ i ∈ D, W i = false)
    (hit : (assess J A B C D t).testBit p = true) :
    Granted J p R W := by
  induction t generalizing A B C D with
  | pack ts =>
    rw [assess] at hit
    obtain ⟨x,hx,bit⟩ := (bit_join _ _).mp hit
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hx
    exact payable hp law no bonus bit
  | tie i j k => exact False.elim (no_tie hp law yes (i := i) (j := j) (k := k) hit)
  | cap k L => exact False.elim (no_cap hp law yes zero (k := k) (L := L) hit)
  | crowded L => exact False.elim (no_crowd hp law yes bonus (L := L) hit)
  | alt a b ia ib =>
    rw [assess,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (ia yes no bonus zero) (ib yes no bonus zero)
  | cut i a b ia ib =>
    rw [assess,Nat.testBit_and,Bool.and_eq_true] at hit
    cases h : R i with
    | true => exact ia (A := i::A) (by simp only [List.forall_mem_cons]; exact ⟨h,yes⟩) no bonus zero hit.1
    | false => exact ib (B := i::B) yes (by simp only [List.forall_mem_cons]; exact ⟨h,no⟩) bonus zero hit.2
  | fee i a b ia ib =>
    rw [assess,Nat.testBit_and,Bool.and_eq_true] at hit
    cases h : W i with
    | true => exact ia (C := i::C) yes no (by simp only [List.forall_mem_cons]; exact ⟨h,bonus⟩) zero hit.1
    | false => exact ib (D := i::D) yes no bonus (by simp only [List.forall_mem_cons]; exact ⟨h,zero⟩) hit.2

theorem checked {p g : Nat} {R W : Nat → Bool} {t : Ticket}
    (hp : p < 2^15) (law : Budget (adj g) p R W) (hit : accept g t = true) :
    Granted (adj g) p R W := by
  have ok : stripe 15 &&& assess (adj g) [] [] [] [] t = stripe 15 := eq_of_beq hit
  have bit := congrArg (fun x : Nat => x.testBit p) ok
  change (stripe 15 &&& assess (adj g) [] [] [] [] t).testBit p = (stripe 15).testBit p at bit
  rw [Nat.testBit_and,bit_stripe,decide_eq_true hp,Bool.true_and] at bit
  have large : p < 2^18 := by omega
  exact sound large law t (A := []) (B := []) (C := []) (D := [])
    (by simp) (by simp) (by simp) (by simp) bit

#print axioms checked
end Formal384b.Q13NineWord
