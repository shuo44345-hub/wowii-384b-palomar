module

public import HSmallFocusDec12
public import Q13NineProjectDec12

@[expose] public section

/-! The same uncolored nine-site law that settles two-guard triples in
the q=13 problem also works on the nine high vertices at q=11.
Here the unassisted sites are precisely those with zero rank bonus. -/
namespace Formal384b.ElevenReuse
open H11SinglePendant (actualHigh)
open H11Rank (degreeOn rankCapacity)
open H11Carry (Pack)
open OddBonus (Case extra base add_rank)
open Q13Nine (I pull Corr nTop nDemand NineInput rank_transfer filtered_bound)
variable {n : Nat} {G : Graph n} {P : Pack G} {f : I ↪ Fin n}
set_option maxHeartbeats 330000

def unpaid (G : Graph n) (f : I ↪ Fin n) :=
  Finset.univ.filter (fun i => extra G (f i) = 0)

theorem zero (i : I) : i ∈ unpaid G f ↔ extra G (f i) = 0 := by simp [unpaid]

variable (C : Case G P) (sites : Corr f Finset.univ (actualHigh G))

include sites in
theorem high (i : I) : f i ∈ actualHigh G :=
  (sites _).mpr ⟨i,Finset.mem_univ _,rfl⟩

include sites in
theorem splitRank (i : I) :
    (pull G f).trianglesAt i + extra G (f i) = G.trianglesAt (f i) := by
  rw [rank_transfer G f sites i]
  exact add_rank G (f i)

include C sites

/-- If a site has two bonus triangles it has a different positive-bonus
neighbor. This is exactly the missing unit in the nine-site upper bound. -/
theorem covered (i : I) (two : 2 ≤ extra G (f i)) :
    1 ≤ degreeOn (pull G f) (Finset.univ \ unpaid G f) i := by
  have h := high sites i
  obtain ⟨z,zh,pos,alt,avoid,_⟩ := C.partner h (by omega) h
  have edge := alt.resolve_left (avoid two).1
  obtain ⟨j,hj,rfl⟩ := (sites z).mp zh
  have off : j ∉ unpaid G f := fun e => (Nat.ne_of_gt pos) ((zero j).mp e)
  exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hj,off⟩,edge⟩⟩

theorem top (i : I) : G.trianglesAt (f i) ≤ nTop (pull G f) (unpaid G f) i := by
  have exactRank := splitRank sites i
  have bound := C.bound (high sites i)
  unfold nTop
  split
  · rename_i h
    have := (zero i).mp h
    omega
  by_cases two : 2 ≤ extra G (f i)
  · have := covered C sites i two
    omega
  omega

theorem input : NineInput (pull G f) (unpaid G f) := by
  have real (i : I) (hi : i ∈ unpaid G f) :
      (pull G f).trianglesAt i = G.trianglesAt (f i) := by
    simpa only [(zero i).mp hi,Nat.add_zero] using splitRank sites i
  constructor
  · intro i hi
    rw [real i hi]
    exact C.ranks.2 _ (high sites i)
  · intro i hi j hj eq
    apply f.injective
    apply C.ranks.1 (high sites i) (high sites j)
    rw [← real i hi,← real j hj]
    exact eq
  intro k
  let X := (actualHigh G).filter (fun x => G.trianglesAt x ≤ k+1)
  have cap : X.card ≤ k := rankCapacity G _ _ k C.ranks.1 C.ranks.2
    (Finset.filter_subset _ _) (fun _ h => (Finset.mem_filter.mp h).2)
  refine Nat.le_trans (filtered_bound f sites ?_) cap
  intro i h
  exact (top C sites i).trans h

/-- A site whose induced degree is at most one cannot have exactly one
bonus: its internal triangle count is zero and its true rank is ≥ 2. -/
theorem request (i : I) : 2 ≤ nDemand (pull G f) (unpaid G f) i + extra G (f i) := by
  have lo := C.ranks.2 _ (high sites i)
  have eq := splitRank sites i
  unfold nDemand
  split
  · omega
  rename_i no
  have nz : extra G (f i) ≠ 0 := fun h => no ((zero i).mpr h)
  split
  · rename_i small
    have d : (pull G f).degree i - 1 = 0 := by omega
    have cap := (pull G f).two_mul_trianglesAt_le_degree_product i
    rw [d,Nat.mul_zero] at cap
    omega
  omega

#print axioms covered
#print axioms input
#print axioms request
end Formal384b.ElevenReuse
