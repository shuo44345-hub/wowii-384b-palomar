module

public import Q13NineWordOrderDec12
public import Q13NineWordSoundDec12

@[expose] public section
namespace Formal384b.Q13NineWord
open Q13SixWord (Rel stripe bit_stripe bit_join bit_ge)
set_option maxHeartbeats 250000

theorem sorted {J : Rel} {p : Nat} (hp : p < 2^18) (order : Ordered J p) :
    (unordered J).testBit p ≠ true := by
  intro bit
  obtain ⟨x,hx,xbit⟩ := (bit_join _ _).mp bit
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,hy,ybit⟩ := (bit_join _ _).mp xbit
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
  rw [raised,Nat.testBit_and,Bool.and_eq_true] at ybit
  obtain ⟨z,hz,zbit⟩ := (bit_join _ _).mp ybit.2
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have low : dg J p m (List.range (m+1)) ≤ k := (bit_most hp _ _).mp ybit.1
  have high : k+1 ≤ dg J p i (List.range (m+1)) := (bit_ge hp _ _).mp zbit
  have le := order m hm i (List.mem_range.mp hi)
  omega

theorem ordered_checked {p g : Nat} {R W : Nat → Bool} {t : Ticket}
    (hp : p < 2^15) (law : Budget (adj g) p R W) (order : Ordered (adj g) p)
    (hit : certify g t = true) : Granted (adj g) p R W := by
  have ok : stripe 15 &&& (unordered (adj g) ||| assess (adj g) [] [] [] [] t) =
      stripe 15 := eq_of_beq hit
  have bit := congrArg (fun x : Nat => x.testBit p) ok
  change (stripe 15 &&& (unordered (adj g) ||| assess (adj g) [] [] [] [] t)).testBit p =
    (stripe 15).testBit p at bit
  rw [Nat.testBit_and,bit_stripe,decide_eq_true hp,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at bit
  have large : p < 2^18 := by omega
  exact sound large law t (A := []) (B := []) (C := []) (D := [])
    (by simp) (by simp) (by simp) (by simp) (bit.resolve_left (sorted large order))

#print axioms ordered_checked
end Formal384b.Q13NineWord
