module

public import Q13NineValuesDec12

@[expose] public section

namespace Formal384b.Q13NineMap
open Q13Nine (I nTop nDemand wideTop wideDemand NineWideInput NineWideTriple)
open Q13NineWord (span rk dg outside total ceiling bill Budget Granted)
open Q13SixWord (Rel)
open H11Rank (degreeOn)
set_option maxHeartbeats 330000
variable {J : Graph 9} {a : I ≃ I} {M : Rel} {p : Nat}

theorem total_cost (tracks : Tracks J a M p) (U A : Finset I) (i : Nat) (hi : i < 9) :
    total M p (flag a U) (flag a A) i = wideTop J U A (pt a i) := by
  unfold total ceiling
  rw [contact_exact tracks i hi U,rank_exact tracks i hi]
  simp only [wideTop,nTop,flag,decide_eq_true_eq]

theorem charge (tracks : Tracks J a M p) (U : Finset I) (i : Nat) (hi : i < 9) :
    bill M p (flag a U) i = nDemand J U (pt a i) := by
  simp only [bill,nDemand,flag,decide_eq_true_eq,total_exact tracks i hi]

theorem count_into (a : I ≃ I) (f : Nat → Bool) (D : Finset I)
    (sub : ∀ i < 9, f i = true → pt a i ∈ D) : (span.filter f).length ≤ D.card := by
  let L := span.filter f
  have nd : L.Nodup := List.filter_sublist.nodup List.nodup_range
  have mem (i : Nat) (hi : i ∈ L.toFinset) : i < 9 ∧ f i = true := by
    simpa [L,span] using hi
  have mono : Set.InjOn (pt a) (↑L.toFinset : Set Nat) :=
    fun _ hi _ hj eq => pt_inj a (mem _ hi).1 (mem _ hj).1 eq
  have incl : L.toFinset.image (pt a) ⊆ D := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact sub i (mem _ hi).1 (mem _ hi).2
  have card := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn mono,List.toFinset_card_of_nodup nd] at card
  exact card

theorem to_budget (tracks : Tracks J a M p) (U A : Finset I) (input : NineWideInput J U A) :
    Budget M p (flag a U) (flag a A) := by
  constructor
  · intro i _ hw
    have xw : pt a i ∈ A := of_decide_eq_true hw
    have xu : pt a i ∉ U := (Finset.mem_sdiff.mp (input.sub xw)).2
    simp [flag,xu]
  · intro i hi hu
    rw [rank_exact tracks i hi]
    exact input.floor _ (of_decide_eq_true hu)
  · intro i hi iu j hj ju eq
    apply pt_inj a hi hj
    apply input.separate (of_decide_eq_true iu) (of_decide_eq_true ju)
    rw [← rank_exact tracks i hi,← rank_exact tracks j hj]
    exact eq
  · intro k
    refine Nat.le_trans (count_into a _ _ ?_) (input.capacity k)
    intro i hi low
    have small : total M p (flag a U) (flag a A) i ≤ k+1 := of_decide_eq_true low
    rw [total_cost tracks U A i hi] at small
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩
  · rintro ⟨j,_,jw⟩
    have live : A.Nonempty := ⟨pt a j,of_decide_eq_true jw⟩
    refine Nat.le_trans (count_into a _ _ ?_) (input.limit live)
    intro i hi low
    obtain ⟨iu,small⟩ := Bool.and_eq_true_iff.mp low
    have seven : rk M p i ≤ 7 := of_decide_eq_true small
    rw [rank_exact tracks i hi] at seven
    exact Finset.mem_filter.mpr ⟨of_decide_eq_true iu,seven⟩

theorem of_granted (tracks : Tracks J a M p) (U A : Finset I)
    (good : Granted M p (flag a U) (flag a A)) : NineWideTriple J U A := by
  obtain ⟨⟨b,c,d⟩,order,pay⟩ := good
  change b < c ∧ c < d ∧ d < 9 at order
  have bc : pt a b ≠ pt a c := fun e => (by omega : b ≠ c) (pt_inj a (by omega) (by omega) e)
  have bd : pt a b ≠ pt a d := fun e => (by omega : b ≠ d) (pt_inj a (by omega) (by omega) e)
  have cd : pt a c ≠ pt a d := fun e => (by omega : c ≠ d) (pt_inj a (by omega) (by omega) e)
  let K : Finset I := {pt a b,pt a c,pt a d}
  have three : K.card = 3 := by simp [K,bc,bd,cd]
  refine ⟨K,three,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := back a x
  by_cases wi : pt a i ∈ A
  · simp [wideDemand,wi]
  have out : ¬(i = b ∨ i = c ∨ i = d) := by
    rintro (rfl | rfl | rfl) <;> exact hx (by simp [K])
  have settled : bill M p (flag a U) i ≤ dg M p i [b,c,d] :=
    pay i hi (by simp [flag,wi]) (fun e => out (Or.inl e))
      (fun e => out (Or.inr (Or.inl e))) (fun e => out (Or.inr (Or.inr e)))
  have nd : [b,c,d].Nodup := by simp [show b ≠ c by omega,show b ≠ d by omega,show c ≠ d by omega]
  have bounded : ∀ j ∈ [b,c,d], j < 9 := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> omega
  have corr : ∀ y, y ∈ K ↔ ∃ j ∈ [b,c,d], pt a j = y := by
    intro y
    constructor
    · intro hy
      simp only [K,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h | h | h
      · exact ⟨b,by simp,h.symm⟩
      · exact ⟨c,by simp,h.symm⟩
      · exact ⟨d,by simp,h.symm⟩
    · rintro ⟨j,hj,rfl⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl <;> simp [K]
  rw [charge tracks U i hi,degree_exact tracks i hi [b,c,d] K nd bounded corr] at settled
  rw [wideDemand,if_neg wi]
  exact settled

#print axioms to_budget
#print axioms of_granted
end Formal384b.Q13NineMap
