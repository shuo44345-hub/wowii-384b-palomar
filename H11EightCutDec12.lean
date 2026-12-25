module

public import H11DominatingPairDec12
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-! One missed point is retained.  The other two keepers are either
an arbitrary valid pair among eight, or a pair crossing an actual
five-by-three cut. No graph enumeration is used. -/
namespace Formal384b.H11SinglePendant
open H11Rank H11TwoAnchorCoverage

variable {n : Nat}

def blocker (G : Graph n) (W : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  W \ insert x (W.filter (fun y => G.adj x y = true))

theorem blockSize (G : Graph n) (W : Finset (Fin n)) (x : Fin n) (hx : x ∈ W) :
    (blocker G W x).card = W.card - (degreeOn G W x + 1) := by
  let N := W.filter (fun y => G.adj x y = true)
  have sub : insert x N ⊆ W := by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | mem
    · exact eq.symm ▸ hx
    · exact (Finset.mem_filter.mp mem).1
  have out : x ∉ N := by simp [N,G.loopless]
  change (W \ insert x N).card = W.card - (N.card + 1)
  rw [Finset.card_sdiff_of_subset sub, Finset.card_insert_of_notMem out]

theorem failureInBlock (G : Graph n) (W B : Finset (Fin n)) (x : Fin n)
    (sub : B ⊆ W) (miss : ¬ Hits G.adj x B) : B ⊆ blocker G W x := by
  intro y hy
  apply Finset.mem_sdiff.mpr
  refine ⟨sub hy,?_⟩
  intro hc
  rcases Finset.mem_insert.mp hc with he | hn
  · exact miss (Or.inl (he ▸ hy))
  · exact miss (Or.inr ⟨y,hy,(Finset.mem_filter.mp hn).2⟩)

theorem escapes {α β : Type} [DecidableEq β] (pool : Finset β) (X : Finset α)
    (T : α → Finset β) (budget : (∑ x ∈ X, (T x).card) < pool.card) :
    ∃ b ∈ pool, ∀ x ∈ X, b ∉ T x := by
  classical
  by_contra no
  have cover : pool ⊆ X.biUnion T := by
    intro b hb
    by_contra away
    exact no ⟨b,hb,fun x hx h => away (Finset.mem_biUnion.mpr ⟨x,hx,h⟩)⟩
  have lower := Finset.card_le_card cover
  have upper := Finset.card_biUnion_le (s := X) (t := T)
  omega

/-- Cost of a row k>=3 among the 28 candidate pairs. -/
theorem smallPairCost (k : Nat) (lb : 3 ≤ k) :
    (8 - (k+1)).choose 2 ≤ 3 + (if k ≤ 3 then 3 else 0) := by
  by_cases eq : k = 3
  · subst k
    decide
  by_cases eq : k = 4
  · subst k
    decide
  by_cases eq : k = 5
  · subst k
    decide
  by_cases eq : k = 6
  · subst k
    decide
  rw [show 8-(k+1) = 0 by omega]
  simp

/-- A blocker of order 5, 4 or at most 3 meets at most 6, 4 or 2
ordered cut pairs. The two factors count real, disjoint intersections. -/
theorem cutPairCost (k u v : Nat) (lb : 2 ≤ k) (cap : u+v ≤ 8-(k+1)) :
    u*v ≤ 2 + (if k ≤ 3 then 2 else 0) + (if k = 2 then 2 else 0) := by
  have casesU : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ v = 0 := by omega
  rcases casesU with h | h | h | h | h | h <;> rw [h] <;> split <;> split <;> omega

theorem smallBlockPair (G : Graph n) (W X : Finset (Fin n))
    (eight : W.card = 8) (sub : X ⊆ W)
    (small : ∀ x ∈ X, 3 ≤ degreeOn G W x)
    (budget : X.card + (X.filter (fun x => degreeOn G W x ≤ 3)).card ≤ 9) :
    ∃ B ⊆ W, B.card = 2 ∧ ∀ x ∈ X, Hits G.adj x B := by
  let T := fun x => (blocker G W x).powersetCard 2
  have row (x : Fin n) (hx : x ∈ X) :
      (T x).card ≤ 3 + (if degreeOn G W x ≤ 3 then 3 else 0) := by
    unfold T
    rw [Finset.card_powersetCard,blockSize G W x (sub hx),eight]
    exact smallPairCost _ (small x hx)
  have total := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,constantCount,weightedCount] at total
  have pool : (W.powersetCard 2).card = 28 := by
    rw [Finset.card_powersetCard,eight]
    decide
  obtain ⟨B,hb,good⟩ := escapes (W.powersetCard 2) X T (by omega)
  obtain ⟨bw,two⟩ := Finset.mem_powersetCard.mp hb
  refine ⟨B,bw,two,?_⟩
  intro x hx
  by_contra miss
  exact good x hx (Finset.mem_powersetCard.mpr ⟨failureInBlock G W B x bw miss,two⟩)

theorem cutProduct (W A T : Finset (Fin n)) :
    (A ∩ T).card + ((W \ A) ∩ T).card ≤ T.card := by
  have dj : Disjoint (A ∩ T) ((W \ A) ∩ T) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).2 (Finset.mem_inter.mp hx).1
  rw [← Finset.card_union_of_disjoint dj]
  apply Finset.card_le_card
  intro x hx
  rcases Finset.mem_union.mp hx with left | right
  · exact (Finset.mem_inter.mp left).2
  · exact (Finset.mem_inter.mp right).2

theorem cutBudget (G : Graph n) (W X : Finset (Fin n))
    (eight : W.card = 8) (sub : X ⊆ W) (floorK : ∀ x ∈ X, 2 ≤ degreeOn G W x)
    (budget : X.card + (X.filter (fun x => degreeOn G W x ≤ 3)).card +
      (X.filter (fun x => degreeOn G W x = 2)).card ≤ 10)
    (x₀ : Fin n) (mem : x₀ ∈ X) (big : degreeOn G W x₀ = 2) (A : Finset (Fin n)) :
    (∑ x ∈ X.erase x₀, ((A ∩ blocker G W x) ×ˢ ((W \ A) ∩ blocker G W x)).card) ≤ 14 := by
  have row (x : Fin n) (hx : x ∈ X.erase x₀) :
      ((A ∩ blocker G W x) ×ˢ ((W \ A) ∩ blocker G W x)).card ≤
        2 + (if degreeOn G W x ≤ 3 then 2 else 0) +
          (if degreeOn G W x = 2 then 2 else 0) := by
    have h := (Finset.mem_erase.mp hx).2
    have cap := cutProduct W A (blocker G W x)
    rw [blockSize G W x (sub h),eight] at cap
    rw [Finset.card_product]
    exact cutPairCost _ _ _ (floorK x h) cap
  have total := Finset.sum_le_sum row
  have ha : x₀ ∈ X.filter (fun x => degreeOn G W x = 2) :=
    Finset.mem_filter.mpr ⟨mem,big⟩
  have hb : x₀ ∈ X.filter (fun x => degreeOn G W x ≤ 3) :=
    Finset.mem_filter.mpr ⟨mem,by omega⟩
  have pm := Finset.card_pos.mpr ⟨x₀,mem⟩
  have pa := Finset.card_pos.mpr ⟨x₀,ha⟩
  have pb := Finset.card_pos.mpr ⟨x₀,hb⟩
  simp only [Finset.sum_add_distrib,constantCount,weightedCount,Finset.filter_erase,
    Finset.card_erase_of_mem mem,Finset.card_erase_of_mem ha,Finset.card_erase_of_mem hb] at total
  omega

theorem bigBlockPair (G : Graph n) (W X : Finset (Fin n))
    (eight : W.card = 8) (sub : X ⊆ W) (floorK : ∀ x ∈ X, 2 ≤ degreeOn G W x)
    (budget : X.card + (X.filter (fun x => degreeOn G W x ≤ 3)).card +
      (X.filter (fun x => degreeOn G W x = 2)).card ≤ 10)
    (x₀ : Fin n) (mem : x₀ ∈ X) (big : degreeOn G W x₀ = 2) :
    ∃ B ⊆ W, B.card = 2 ∧ ∀ x ∈ X, Hits G.adj x B := by
  let A := blocker G W x₀
  let T := fun x => (A ∩ blocker G W x) ×ˢ ((W \ A) ∩ blocker G W x)
  have asub : A ⊆ W := Finset.sdiff_subset
  have five : A.card = 5 := by
    unfold A
    rw [blockSize G W x₀ (sub mem),eight,big]
  have pool : (A ×ˢ (W \ A)).card = 15 := by
    rw [Finset.card_product,Finset.card_sdiff_of_subset asub,eight,five]
  have bound : (∑ x ∈ X.erase x₀, (T x).card) ≤ 14 :=
    cutBudget G W X eight sub floorK budget x₀ mem big A
  obtain ⟨⟨u,v⟩,hp,good⟩ := escapes (A ×ˢ (W \ A)) (X.erase x₀) T (by omega)
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
  have ua : u ∈ A := hu
  have va : v ∈ W \ A := hv
  obtain ⟨vw,out⟩ := Finset.mem_sdiff.mp va
  have uv : u ≠ v := fun eq => out (eq ▸ ua)
  have bw : ({u,v} : Finset (Fin n)) ⊆ W := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact asub ua
    · exact vw
  refine ⟨{u,v},bw,by simp [uv],?_⟩
  intro x hx
  by_contra miss
  have fail := failureInBlock G W _ x bw miss
  have ux := fail (show u ∈ ({u,v} : Finset (Fin n)) by simp)
  have vx := fail (show v ∈ ({u,v} : Finset (Fin n)) by simp)
  by_cases atBig : x = x₀
  · subst x
    exact out vx
  · exact good x (Finset.mem_erase.mpr ⟨atBig,hx⟩)
      (Finset.mk_mem_product (Finset.mem_inter.mpr ⟨ua,ux⟩) (Finset.mem_inter.mpr ⟨va,vx⟩))

theorem pairOfCutBudgets (G : Graph n) (W X : Finset (Fin n))
    (eight : W.card = 8) (sub : X ⊆ W) (floorK : ∀ x ∈ X, 2 ≤ degreeOn G W x)
    (bud1 : X.card + (X.filter (fun x => degreeOn G W x ≤ 3)).card ≤ 9)
    (bud2 : X.card + (X.filter (fun x => degreeOn G W x ≤ 3)).card +
      (X.filter (fun x => degreeOn G W x = 2)).card ≤ 10) :
    ∃ B ⊆ W, B.card = 2 ∧ ∀ x ∈ X, Hits G.adj x B := by
  by_cases big : ∃ x ∈ X, degreeOn G W x = 2
  · obtain ⟨x,hx,hk⟩ := big
    exact bigBlockPair G W X eight sub floorK bud2 x hx hk
  · apply smallBlockPair G W X eight sub _ bud1
    intro x hx
    have no : degreeOn G W x ≠ 2 := fun eq => big ⟨x,hx,eq⟩
    have lb := floorK x hx
    omega

#print axioms pairOfCutBudgets
end Formal384b.H11SinglePendant
