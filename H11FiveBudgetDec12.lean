module

public import H11LinkRanksDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Five
open H11Rank
variable {n : Nat} {G : Graph n}

structure Case (G : Graph n) where
  F : Physical G
  A : Frame F
  five : (unpaid F).card = 5
  no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7

theorem cross (G : Graph n) (X Y : Finset (Fin n)) :
    (∑ x ∈ X, degreeOn G Y x) = ∑ y ∈ Y, degreeOn G X y := by
  unfold degreeOn
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [G.symm]

namespace Case
variable (B : Case G)

abbrev U := B.F.U
abbrev H := insert B.F.s B.U
abbrev T := unpaid B.F
abbrev P := paid B.F
abbrev d (x : Fin n) := degreeOn G B.T x
abbrev a (x : Fin n) := degreeOn G B.P x
abbrev h (x : Fin n) := degreeOn G B.U x
abbrev D := ∑ t ∈ B.T, B.d t
abbrev C := ∑ p ∈ B.P, B.d p
abbrev M := B.T.filter (fun t => B.d t = 2)
abbrev L := B.T.filter (fun t => B.d t = 1)
abbrev Z := B.P.filter (fun t => B.d t = 0)
abbrev S := B.P.filter (fun t => B.d t = 1)
abbrev E := B.P.filter (fun t => B.d t = 2)
abbrev rare := B.T.filter (fun t => B.h t = 3)
abbrev small := B.T.filter (fun t => B.h t ≤ 4)

theorem tu : B.T ⊆ B.U := unpaidIn B.F
theorem pu : B.P ⊆ B.U := paidIn B.F
theorem pt {x : Fin n} (xp : x ∈ B.P) : x ∉ B.T := (Finset.mem_sdiff.mp xp).2
theorem adj {x : Fin n} (xp : x ∈ B.P) : G.adj x B.F.s = true :=
  (paidIff B.F x (B.pu xp)).mp xp
theorem size : B.P.card = 5 := by
  unfold P paid
  rw [Finset.card_sdiff_of_subset (unpaidIn B.F),B.five,B.F.ten]

theorem parts (x : Fin n) : B.d x + B.a x = B.h x := by
  rw [Nat.add_comm]
  unfold d a h degreeOn
  have sub : B.T.filter (fun y => G.adj x y = true) ⊆ B.U.filter (fun y => G.adj x y = true) :=
    fun _ h => Finset.mem_filter.mpr ⟨B.tu (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have eq : B.P.filter (fun y => G.adj x y = true) =
      B.U.filter (fun y => G.adj x y = true) \ B.T.filter (fun y => G.adj x y = true) := by
    ext y
    simp only [P,paid,Finset.mem_filter,Finset.mem_sdiff,T,U]
    by_cases e : G.adj x y = true <;> simp [e]
  rw [eq,Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]

theorem touch (x : Fin n) (xu : x ∈ B.U) : (touches G B.T x).card ≤ 3 := by
  have n := missesCount B.F x
  rw [B.five] at n
  change (missed B.F x).card + (touches G B.T x).card = 5 at n
  by_contra h
  exact B.no (originalOfAtMostOneMiss B.A x xu (by omega))

theorem td (x : Fin n) (xt : x ∈ B.T) : B.d x ≤ 2 := by
  have t := B.touch x (B.tu xt)
  rw [touchDegree G _ x xt] at t
  exact Nat.le_of_succ_le_succ t

theorem pd (x : Fin n) (xp : x ∈ B.P) : B.d x ≤ 3 := by
  have sub : nbr G B.T x ⊆ touches G B.T x := by
    intro t ht
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨mem,Or.inr e⟩
  exact (Finset.card_le_card sub).trans (B.touch x (B.pu xp))

theorem tfloor (x : Fin n) (xt : x ∈ B.T) : 3 ≤ B.h x := by
  have d := internalFloor B.A x (B.tu xt)
  rw [unpaidDegree B.F x xt] at d
  exact d

theorem pfloor (x : Fin n) (xp : x ∈ B.P) : 2 ≤ B.h x := by
  have d := internalFloor B.A x (B.pu xp)
  rw [Cycle.degreeAdd G _ _ _ B.F.hubOut,Cycle.bitBy _ _ _ (B.adj xp)] at d
  change 3 ≤ 1 + B.h x at d
  omega

theorem charges : B.D = 2 * B.M.card + B.L.card ∧
    B.C + 3 * B.Z.card + 2 * B.S.card + B.E.card = 15 ∧
    B.D + B.C = ∑ t ∈ B.T, B.h t := by
  refine ⟨?_,?_,?_⟩
  · have eq (x : Fin n) (hx : x ∈ B.T) :
        B.d x = (if B.d x = 2 then 2 else 0) + (if B.d x = 1 then 1 else 0) := by
      have d := B.td x hx
      split <;> split <;> omega
    have c := Finset.sum_congr rfl eq
    rw [Finset.sum_add_distrib,weightedCount,weightedCount,one_mul] at c
    exact c
  · have eq (x : Fin n) (hx : x ∈ B.P) :
        B.d x + (if B.d x = 0 then 3 else 0) + (if B.d x = 1 then 2 else 0) +
          (if B.d x = 2 then 1 else 0) = 3 := by
      have d := B.pd x hx
      split <;> split <;> split <;> omega
    have c := Finset.sum_congr rfl eq
    simp only [Finset.sum_add_distrib,weightedCount,one_mul,constantCount,B.size] at c
    exact c
  · unfold D C d
    rw [cross G B.P B.T,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => B.parts x)

theorem counts : B.M.card + B.L.card ≤ 5 ∧ B.D ≤ 10 ∧ ∃ e : Nat, B.D = 2 * e := by
  have dis : Disjoint B.M B.L := by
    apply Finset.disjoint_left.mpr
    intro t ht hl
    have h := (Finset.mem_filter.mp ht).2
    have i := (Finset.mem_filter.mp hl).2
    omega
  have sub : B.M ∪ B.L ⊆ B.T := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,show B.T.card = 5 from B.five] at bound
  have d := B.charges.1
  exact ⟨bound,by omega, handshake G B.T⟩

theorem rareCap : B.rare.card ≤ 2 := by
  obtain ⟨inj,lb,prod⟩ := rankFacts B.A
  apply rankCapacity G B.U _ 2 inj lb (fun _ h => B.tu (Finset.mem_filter.mp h).1)
  intro x hx
  obtain ⟨xt,d⟩ := Finset.mem_filter.mp hx
  have cap := prod x (B.tu xt)
  rw [unpaidDegree B.F x xt,show degreeOn G B.F.U x = 3 from d] at cap
  omega

theorem smallCap : B.small.card ≤ 4 := by
  obtain ⟨inj,lb,_⟩ := rankFacts B.A
  apply rankCapacity G B.U _ 4 inj lb (fun _ h => B.tu (Finset.mem_filter.mp h).1)
  intro x hx
  obtain ⟨xt,d⟩ := Finset.mem_filter.mp hx
  have cap := (Link.residual B.A B.no x (B.tu xt)).2
  rw [if_neg (Finset.mem_filter.mp xt).2,Nat.add_zero] at cap
  change G.trianglesAt x ≤ Link.ceiling (B.h x) at cap
  unfold Link.ceiling at cap
  split at cap
  · omega
  · rw [if_pos (show B.h x = 4 by omega)] at cap
    exact cap

theorem budget : 19 ≤ B.D + B.C ∧ (B.D + B.C = 19 → B.rare.card = 2) := by
  have row (x : Fin n) (xt : x ∈ B.T) : 5 ≤ B.h x +
      (if B.h x = 3 then 1 else 0) + (if B.h x ≤ 4 then 1 else 0) := by
    have l := B.tfloor x xt
    split <;> split <;> omega
  have total := Finset.sum_le_sum row
  rw [constantCount,show B.T.card = 5 from B.five, Finset.sum_add_distrib,
      Finset.sum_add_distrib,weightedCount,weightedCount,one_mul,one_mul,
      ← B.charges.2.2] at total
  have sm := B.smallCap
  have rare := B.rareCap
  change 25 ≤ B.D + B.C + B.rare.card + B.small.card at total
  omega

#print axioms counts
#print axioms budget
end Case
end Formal384b.H11SinglePendant.Five
