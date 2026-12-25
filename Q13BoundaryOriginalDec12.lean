module

public import Q13ActualRemotePartitionDec12
public import Q15ColumnRanksAstraV2Dec12

@[expose] public section

/-! Exact local test for the fixed-root family D = {a,b,z} ∪ K.
The leaf's edge is counted in the test, even though it never contributes
a triangle. The existence of a passing triple is not assumed globally. -/
namespace Formal384b.Q13Boundary
open K7PhysicalRank (V)
open Q13K7ActualMiddle (mark count_real_six)
open Q15Root (Ear)
open H11Rank (degreeOn nbr)
open H11SinglePendant (edgeNe)
variable {G : Graph 13}

def Fits (E : Ear G) (K : Finset V) : Prop :=
  ∀ x ∈ E.free, x ∉ K → 2 ≤ degreeOn G E.fixed x + degreeOn G K x

def Feasible (E : Ear G) : Prop :=
  ∃ K ∈ E.free.powersetCard 3, Fits E K

theorem pool_size (E : Ear G) : (E.free.powersetCard 3).card = 84 := by
  rw [Finset.card_powersetCard,E.freeCard]
  decide

private theorem mark_iff (G : Graph 13) (D : Finset V) :
    TwoDominating G (mark D) ↔ ∀ x : V, x ∉ D → 2 ≤ degreeOn G D x := by
  constructor
  · intro dom x off
    obtain ⟨a,b,ne,xa,xb,ad,bd⟩ := dom x (by simp [mark,off])
    apply Finset.one_lt_card.mpr
    exact ⟨a,Finset.mem_filter.mpr ⟨by simpa [mark] using ad,xa⟩,
      b,Finset.mem_filter.mpr ⟨by simpa [mark] using bd,xb⟩,ne⟩
  · intro deg x hx
    have off : x ∉ D := by simpa [mark] using hx
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (deg x off)
    obtain ⟨ad,xa⟩ := Finset.mem_filter.mp ha
    obtain ⟨bd,xb⟩ := Finset.mem_filter.mp hb
    exact ⟨a,b,ne,xa,xb,by simp [mark,ad],by simp [mark,bd]⟩

theorem fixed_iff (E : Ear G) (K : Finset V) (sub : K ⊆ E.free) :
    TwoDominating G (mark (E.fixed ∪ K)) ↔ Fits E K := by
  have split (x : V) :
      degreeOn G (E.fixed ∪ K) x = degreeOn G E.fixed x + degreeOn G K x := by
    have dis : Disjoint (nbr G E.fixed x) (nbr G K x) :=
      Finset.disjoint_left.mpr (fun _ hf hk =>
        E.fixedOutside (Finset.mem_filter.mp hf).1 (sub (Finset.mem_filter.mp hk).1))
    unfold degreeOn
    unfold nbr at dis
    rw [Finset.filter_union,Finset.card_union_of_disjoint dis]
  rw [mark_iff]
  constructor
  · intro dom x xf xk
    rw [← split]
    apply dom
    intro hx
    exact (Finset.mem_union.mp hx).elim (fun f => E.fixedOutside f xf) xk
  · intro fits x off
    by_cases xt : x = E.t
    · subst x
      apply Finset.one_lt_card.mpr
      exact ⟨E.a,Finset.mem_filter.mpr ⟨by simp [Ear.fixed],(G.symm _ _).trans E.atip⟩,
        E.b,Finset.mem_filter.mpr ⟨by simp [Ear.fixed],(G.symm _ _).trans E.btip⟩,
        edgeNe G E.ab⟩
    have xa : x ≠ E.a := fun h => off (by simp [Ear.fixed,h])
    have xb : x ≠ E.b := fun h => off (by simp [Ear.fixed,h])
    have xz : x ≠ E.z := fun h => off (by simp [Ear.fixed,h])
    have xk : x ∉ K := fun h => off (Finset.mem_union.mpr (Or.inr h))
    rw [split]
    exact fits x ((free_mem E x).mpr ⟨xa,xb,xt,xz⟩) xk

theorem original (E : Ear G) (ok : Feasible E) :
    ∃ S, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ 6 := by
  obtain ⟨K,pool,fit⟩ := ok
  obtain ⟨sub,three⟩ := Finset.mem_powersetCard.mp pool
  have dis : Disjoint E.fixed K :=
    Finset.disjoint_left.mpr (fun _ hf hk => E.fixedOutside hf (sub hk))
  have size : E.fixed.card = 3 := by simp [Ear.fixed,edgeNe G E.ab,E.az,E.bz]
  exact count_real_six G E.fixed K dis size three ((fixed_iff E K sub).mpr fit)

#print axioms pool_size
#print axioms fixed_iff
#print axioms original
end Formal384b.Q13Boundary
