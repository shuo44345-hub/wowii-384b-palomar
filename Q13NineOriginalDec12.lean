module

public import Q13NineRankDec12

@[expose] public section

/-! Only the statement Uniform remains on nine uncolored vertices.
All its hypotheses are consequences of the supplied 13-vertex graph. -/
namespace Formal384b.Q13Nine
open Q15Root (Ear)
open Q13Boundary (R P A B R_mem free_floor Feasible)
open K7PhysicalRank (V)
open K7PhysicalMiddle (ranks_injective)
open H11Rank (nbr degreeOn edgeCount oriented)
open H11SinglePendant (edgeNe)
set_option maxHeartbeats 210000
variable {G : Graph 13}

structure Input (G : Graph 13) (F U : Finset V) : Prop where
  nine : F.card = 9
  sub : U ⊆ F
  floor : ∀ x ∈ U, 2 ≤ r G F x
  separate : Set.InjOn (r G F) (↑U : Set V)
  capacity : ∀ k, (F.filter (fun x => top G F U x ≤ k+1)).card ≤ k

def Triple (G : Graph 13) (F U : Finset V) : Prop :=
  ∃ K ⊆ F, K.card = 3 ∧ ∀ x ∈ F, x ∉ K → demand G F U x ≤ degreeOn G K x

def Uniform : Prop := ∀ (J : Graph 13) (F U : Finset V), Input J F U → Triple J F U

theorem actual_input (E : Ear G) (q : triangleValueCount G = 13) :
    Input G E.free (R E) := by
  have sub : R E ⊆ E.free := fun x h => (R_mem E x).mp h |>.1
  refine ⟨E.freeCard,sub,?_,?_,top_capacity E q⟩
  · intro x hx
    rw [← remote_exact E _ hx]
    exact free_floor E q _ (sub hx)
  · intro x hx y hy eq
    apply ranks_injective G q
    rw [remote_exact E x hx,remote_exact E y hy,eq]

theorem small_forced (E : Ear G) (q : triangleValueCount G = 13) (x : V)
    (xf : x ∈ E.free) (few : degreeOn G E.free x ≤ 1) :
    G.adj x E.a = true ∧ G.adj x E.b = true := by
  have zero : r G E.free x = 0 := by
    unfold r edgeCount
    apply Finset.sum_eq_zero
    intro y hy
    apply Finset.sum_eq_zero
    intro z hz
    have le : (nbr G E.free x).card ≤ 1 := few
    have yz := Finset.card_le_one.mp le y hy z hz
    subst z
    simp [oriented]
  have bound : d G E.free (R E) x ≤ degreeOn G E.free x := by
    unfold d degreeOn
    apply Finset.card_le_card
    intro y hy
    obtain ⟨h,xy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,xy⟩
  apply forced E q x xf
  rw [zero,Nat.zero_add]
  exact Nat.lt_succ_of_le (le_trans bound few)

theorem one_fixed (E : Ear G) (x : V) (xf : x ∈ E.free) (out : x ∉ R E) :
    1 ≤ degreeOn G E.fixed x := by
  have xp : x ∈ P E := by
    by_contra miss
    exact out (Finset.mem_sdiff.mpr ⟨xf,miss⟩)
  unfold degreeOn
  apply Finset.card_pos.mpr
  rcases Finset.mem_union.mp xp with xa|xb
  · exact ⟨E.a,Finset.mem_filter.mpr
      ⟨by simp [Ear.fixed],(G.symm _ _).trans (Finset.mem_filter.mp xa).2⟩⟩
  · exact ⟨E.b,Finset.mem_filter.mpr
      ⟨by simp [Ear.fixed],(G.symm _ _).trans (Finset.mem_filter.mp xb).2⟩⟩

theorem to_fixed (E : Ear G) (q : triangleValueCount G = 13)
    (ok : Triple G E.free (R E)) : Feasible E := by
  obtain ⟨K,sub,three,pay⟩ := ok
  refine ⟨K,Finset.mem_powersetCard.mpr ⟨sub,three⟩,?_⟩
  intro x xf out
  have guard := pay x xf out
  unfold demand at guard
  by_cases xu : x ∈ R E
  · rw [if_pos xu] at guard
    exact Nat.le_trans guard (Nat.le_add_left _ _)
  rw [if_neg xu] at guard
  by_cases small : degreeOn G E.free x ≤ 1
  · obtain ⟨xa,xb⟩ := small_forced E q x xf small
    have two : 2 ≤ degreeOn G E.fixed x := Finset.one_lt_card.mpr
      ⟨E.a,Finset.mem_filter.mpr ⟨by simp [Ear.fixed],xa⟩,
       E.b,Finset.mem_filter.mpr ⟨by simp [Ear.fixed],xb⟩,edgeNe G E.ab⟩
    exact Nat.le_trans two (Nat.le_add_right _ _)
  rw [if_neg small] at guard
  exact Nat.add_le_add (one_fixed E x xf xu) guard

theorem original (law : Uniform) (G : Graph 13) (z v : V)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1) (deg : G.degree v = 2) :
    ∃ S, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ 6 := by
  obtain ⟨E,_,_,_⟩ := Q13Boundary.locate G z v q leaf deg
  exact Q13Boundary.original E (to_fixed E q (law G _ _ (actual_input E q)))

#print axioms actual_input
#print axioms small_forced
#print axioms to_fixed
#print axioms original
end Formal384b.Q13Nine
