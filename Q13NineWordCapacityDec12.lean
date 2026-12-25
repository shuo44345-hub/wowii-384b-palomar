module

public import Q13NineWordPayDec12
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Formal384b.Q13NineWord
open Q13SixWord (Rel Tri bit_meet onBit)
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
variable {p : Nat} {J : Rel} {R W : Nat → Bool} {A C D : List Nat}

private theorem contained {L T : List Nat} (u : L.Nodup) (v : T.Nodup)
    (h : ∀ i ∈ L, i ∈ T) : L.length ≤ T.length := by
  rw [← List.toFinset_card_of_nodup u,← List.toFinset_card_of_nodup v]
  exact Finset.card_le_card fun i hi => List.mem_toFinset.mpr (h i (List.mem_toFinset.mp hi))

private theorem dg_le (J : Rel) (p i : Nat) (yes : ∀ j ∈ A, R j = true) :
    dg J p i (outside R) ≤ dg J p i (rest A) := by
  unfold dg card
  rw [List.filter_map,List.filter_map,List.length_map,List.length_map]
  apply contained
  · exact List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)
  · exact List.filter_sublist.nodup (List.filter_sublist.nodup List.nodup_range)
  intro j hj
  obtain ⟨ho,edge⟩ := List.mem_filter.mp hj
  obtain ⟨js,nr⟩ := List.mem_filter.mp ho
  have ja : j ∉ A := by
    intro h
    have a := yes j h
    simp [a] at nr
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨js,decide_eq_true ja⟩,edge⟩

theorem cheap_bound (hp : p < 2^18) (law : Budget J p R W)
    (yes : ∀ i ∈ A, R i = true) (zero : ∀ i ∈ D, W i = false)
    {k : Nat} {t : Tri} (ht : t.1 < 9) (bit : (cheap J A D k t).testBit p = true) :
    total J p R W t.1 ≤ k+1 := by
  unfold cheap at bit
  split at bit
  · rename_i ia
    split at bit
    · rename_i ok
      have ra := yes _ ia
      have w : W t.1 = false := by
        cases h : W t.1 with
        | false => rfl
        | true => exact Bool.noConfusion (ra.symm.trans (law.disj _ ht h))
      have r : rk J p t.1 ≤ t.2.1 := (bit_most hp _ _).mp bit
      simpa [total,ceiling,ra,w] using Nat.le_trans r ok
    · simp at bit
  · by_cases ok : t.2.1 + 2*t.2.2 + (if t.1 ∈ D then 0 else 1) ≤ k
    · rw [if_pos ok] at bit
      rw [Nat.testBit_and,Bool.and_eq_true] at bit
      have r : rk J p t.1 ≤ t.2.1 := (bit_most hp _ _).mp bit.1
      have q : dg J p t.1 (rest A) ≤ t.2.2 := (bit_most hp _ _).mp bit.2
      have qq := Nat.le_trans (dg_le J p t.1 yes) q
      have w : (if W t.1 then 1 else 0 : Nat) ≤ (if t.1 ∈ D then 0 else 1) := by
        by_cases id : t.1 ∈ D
        · simp [id,zero _ id]
        · rw [if_neg id]; split <;> omega
      unfold total ceiling
      split <;> omega
    · rw [if_neg ok] at bit; simp at bit

theorem no_cap (hp : p < 2^18) (law : Budget J p R W)
    (yes : ∀ i ∈ A, R i = true) (zero : ∀ i ∈ D, W i = false)
    {k : Nat} {L : List Tri} (bit : (limited J A D k L).testBit p = true) :
    False := by
  unfold limited at bit
  split at bit
  · rename_i valid
    obtain ⟨nd,many,all⟩ := valid
    let pool := span.filter (fun i => decide (total J p R W i ≤ k+1))
    have sub : ∀ i ∈ L.map Prod.fst, i ∈ pool := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
      have h9 : t.1 < 9 := of_decide_eq_true (List.all_eq_true.mp all t ht)
      have live := (bit_meet hp _).mp bit _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
      exact List.mem_filter.mpr ⟨List.mem_range.mpr h9,decide_eq_true (cheap_bound hp law yes zero h9 live)⟩
    have length := contained nd (List.filter_sublist.nodup List.nodup_range) sub
    rw [List.length_map] at length
    exact Nat.not_le_of_gt many (Nat.le_trans length (law.capacity k))
  · simp at bit

theorem no_crowd (hp : p < 2^18) (law : Budget J p R W)
    (yes : ∀ i ∈ A, R i = true) (bonus : ∀ i ∈ C, W i = true)
    {L : List Nat} (bit : (six J A C L).testBit p = true) :
    False := by
  unfold six at bit
  split at bit
  · rename_i ok
    obtain ⟨nd,many,all,paid⟩ := ok
    obtain ⟨x,hx,h9⟩ := List.any_eq_true.mp paid
    have cap := law.sparse ⟨x,of_decide_eq_true h9,bonus _ hx⟩
    let pool := span.filter fun i => R i && decide (rk J p i ≤ 7)
    have sub : ∀ i ∈ L, i ∈ pool := by
      intro i hi
      obtain ⟨h9,ia⟩ := of_decide_eq_true (List.all_eq_true.mp all i hi)
      have live := (bit_meet hp _).mp bit _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
      have low : rk J p i ≤ 7 := (bit_most hp _ _).mp live
      exact List.mem_filter.mpr ⟨List.mem_range.mpr h9,Bool.and_eq_true_iff.mpr ⟨yes _ ia,decide_eq_true low⟩⟩
    have length := contained nd (List.filter_sublist.nodup List.nodup_range) sub
    exact Nat.not_le_of_gt many (Nat.le_trans length cap)
  · simp at bit

#print axioms no_cap
#print axioms no_crowd
end Formal384b.Q13NineWord
