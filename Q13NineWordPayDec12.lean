module

public import Q13NineWideWordDec12

@[expose] public section

namespace Formal384b.Q13NineWord
open Q13SixWord (Rel Tri Valid full lit col stripe ge join meet onBit
  bit_full bit_ge bit_join bit_meet)
set_option maxHeartbeats 350000
set_option maxRecDepth 8000
variable {p : Nat} {J : Rel} {R W : Nat → Bool} {A B C : List Nat}

theorem bit_most (hp : p < 2^18) (L : List Nat) (k : Nat) :
    (atMost L k).testBit p = true ↔ card p L ≤ k := by
  rw [atMost,Nat.testBit_xor,bit_full hp]
  have cond := bit_ge hp L (k+1)
  change _ ↔ k+1 ≤ card p L at cond
  cases e : (ge L (k+1)).testBit p <;> rw [e] at cond <;> simp at cond ⊢ <;> omega

theorem payable (hp : p < 2^18) (law : Budget J p R W)
    (negative : ∀ i ∈ B, R i = false) (bonus : ∀ i ∈ C, W i = true) {T : Tri} (hit : (freeWin J B C T).testBit p = true) :
    Granted J p R W := by
  unfold freeWin at hit
  split at hit
  · rename_i valid
    refine ⟨T,valid,?_⟩
    intro i hi wi ai bi ci
    have outside : i ∉ C := fun ic => Bool.noConfusion ((bonus i ic).symm.trans wi)
    have live := (bit_meet hp _).mp hit _ (List.mem_map.mpr
      ⟨i,show i ∈ rest C from List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true outside⟩,rfl⟩)
    have off : ¬(i = T.1 ∨ i = T.2.1 ∨ i = T.2.2) := by simp [ai,bi,ci]
    let D := [T.1,T.2.1,T.2.2]
    rw [permit,if_neg off] at live
    change (ge (D.map (J i)) 2 ||| ((if i ∈ B then full else atMost (triangles J i) 1) &&&
      (ge (D.map (J i)) 1 ||| atMost (span.map (J i)) 1))).testBit p = true at live
    rw [Nat.testBit_or,Bool.or_eq_true] at live
    rcases live with two|lower
    · have high : 2 ≤ dg J p i D := (bit_ge hp _ _).mp two
      refine Nat.le_trans ?_ high
      unfold bill
      split
      · exact Nat.le_refl _
      · split <;> omega
    rw [Nat.testBit_and,Bool.and_eq_true] at lower
    have free : R i = false := by
      by_cases ib : i ∈ B
      · exact negative i ib
      have small := lower.1
      rw [if_neg ib,bit_most hp] at small
      have low : rk J p i ≤ 1 := small
      cases ri : R i with
      | false => rfl
      | true => have h := law.floor i hi ri; omega
    rw [bill,free,if_neg (by decide : ¬false = true)]
    have one := lower.2
    rw [Nat.testBit_or,Bool.or_eq_true] at one
    rcases one with paid|few
    · have high : 1 ≤ dg J p i D := (bit_ge hp _ _).mp paid
      refine Nat.le_trans ?_ high
      split <;> omega
    · have small : dg J p i span ≤ 1 := (bit_most hp _ _).mp few
      rw [if_pos small]
      exact Nat.zero_le _
  · simp at hit

theorem no_tie (hp : p < 2^18) (law : Budget J p R W)
    (positive : ∀ i ∈ A, R i = true) {i j k : Nat} (hit : (same J A i j k).testBit p = true) :
    False := by
  unfold same at hit
  split at hit
  · rename_i ok
    obtain ⟨hi,hj,ne,ia,ja⟩ := ok
    simp only [Nat.testBit_and,Bool.and_eq_true,bit_ge hp,bit_most hp] at hit
    have ri : rk J p i = k := Nat.le_antisymm hit.1.1 hit.1.2
    have rj : rk J p j = k := Nat.le_antisymm hit.2.1 hit.2.2
    exact ne (law.separate i hi (positive i ia) j hj (positive j ja) (ri.trans rj.symm))
  · simp at hit

#print axioms payable
#print axioms no_tie
end Formal384b.Q13NineWord
