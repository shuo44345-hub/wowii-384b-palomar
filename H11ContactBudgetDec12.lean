module

public import H11LowReserveDec12

@[expose] public section

namespace Formal384b.H11Reserve
open H11SinglePendant H11Rank
variable {n : Nat}

def shortLow (G : Graph n) (L : Finset (Fin n)) : Finset (Fin n) :=
  L.filter (fun a => degreeOn G (touches G L) a ≤ 1)

def repeatHigh (G : Graph n) (L : Finset (Fin n)) (k : Nat) : Finset (Fin n) :=
  (touches G L).filter (fun v => k ≤ degreeOn G L v)

theorem costBound (G : Graph n) (L : Finset (Fin n))
    (two : ∀ t ∈ L, G.degree t = 2) :
    (touches G L).card + (shortLow G L).card + (repeatHigh G L 2).card +
      (repeatHigh G L 3).card ≤ 2*L.card := by
  let R := touches G L
  have upper (a : Fin n) (al : a ∈ L) :
      degreeOn G R a + (if degreeOn G R a ≤ 1 then 1 else 0) ≤ 2 := by
    have atMost : degreeOn G R a ≤ G.degree a :=
      degreeLower G a _ (fun _ hy => (Finset.mem_filter.mp hy).2)
    rw [two a al] at atMost
    split <;> omega
  have lower (v : Fin n) (vr : v ∈ R) :
      1 + (if 2 ≤ degreeOn G L v then 1 else 0) +
        (if 3 ≤ degreeOn G L v then 1 else 0) ≤ degreeOn G L v := by
    obtain ⟨t,tl,tv⟩ := (Finset.mem_filter.mp vr).2
    have pos : 0 < degreeOn G L v :=
      Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨tl,(G.symm _ _).trans tv⟩⟩
    split <;> split <;> omega
  have hi := Finset.sum_le_sum upper
  have lo := Finset.sum_le_sum lower
  rw [Finset.sum_add_distrib,weightedCount,one_mul,constantCount,Five.cross] at hi
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,weightedCount,weightedCount,
    constantCount,one_mul,one_mul,one_mul] at lo
  change R.card + (L.filter (fun a => degreeOn G R a ≤ 1)).card +
    (R.filter (fun v => 2 ≤ degreeOn G L v)).card +
      (R.filter (fun v => 3 ≤ degreeOn G L v)).card ≤ _
  omega

/-- If the conjectured bound fails, the sum of all degree defects on
    the two sides of the low/high cut is at most one. -/
theorem contactBudget (G : Graph n) (L : Finset (Fin n))
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (two : ∀ t ∈ L, G.degree t = 2)
    (ind : ∀ t ∈ L, ∀ v ∈ L, G.adj t v ≠ true) :
    (shortLow G L).card + (repeatHigh G L 2).card + (repeatHigh G L 3).card ≤ 1 ∧
    (repeatHigh G L 3).card = 0 ∧
    2 * L.card ≤ G.highCount + 1 := by
  have cap := G.triangleValueCount_le_highCount_add_two
  have no : ¬ 2*((triangleValueCount G + 1)/2) + (touches G L).card ≤
      G.highCount + 2 * L.card + 1 :=
    fun slack => bad (independentLow G L two ind slack).2
  have cost := costBound G L two
  have roots : (touches G L).card ≤ G.highCount :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (actualHighCard G).le
  have nested : repeatHigh G L 3 ⊆ repeatHigh G L 2 := by
    intro v hv
    obtain ⟨vr,deg⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨vr,by omega⟩
  have both := Finset.card_le_card nested
  omega

#print axioms costBound
#print axioms contactBudget
end Formal384b.H11Reserve
