module

public import H11HubSumDec12
public import H11J7CompleteDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n}

/-- Eleven distinct ranks in [2,12] have sum 77. -/
theorem rankSum77 (G : Graph n) (H : Finset (Fin n)) (size : H.card = 11)
    (inj : Set.InjOn G.trianglesAt (↑H : Set (Fin n)))
    (low : ∀ v ∈ H, 2 ≤ G.trianglesAt v)
    (high : ∀ v ∈ H, G.trianglesAt v ≤ 12) :
    (∑ v ∈ H, G.trianglesAt v) = 77 := by
  let code := fun v => G.trianglesAt v - 2
  have mono : Set.InjOn code (↑H : Set (Fin n)) := by
    intro i hi j hj eq
    have a := low _ hi
    have b := low _ hj
    apply inj hi hj
    change G.trianglesAt i - 2 = G.trianglesAt j - 2 at eq
    omega
  have cover : H.image code = Finset.range 11 := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
      have cap := high v hv
      apply Finset.mem_range.mpr
      unfold code
      omega
    · rw [Finset.card_image_of_injOn mono,Finset.card_range,size]
  have exactSum : (∑ i ∈ Finset.range 11, (i + 2)) = 77 := by decide +kernel
  calc
    (∑ v ∈ H, G.trianglesAt v) = ∑ v ∈ H, (code v + 2) := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (Nat.sub_add_cancel (low v hv)).symm
    _ = ∑ i ∈ H.image code, (i + 2) := by rw [Finset.sum_image mono]
    _ = 77 := by rw [cover,exactSum]

theorem LoneTipPair.largeRank (P : LoneTipPair G) (q : triangleValueCount G = 13)
    (h : G.highCount = 11) : ∃ f ∈ actualHigh G, 13 ≤ G.trianglesAt f := by
  have size : (actualHigh G).card = 11 := (actualHighCard G).trans h
  obtain ⟨inj,low⟩ := separation G (actualHigh G) (by omega) (by
    intro v hv
    rw [memHigh] at hv
    omega)
  by_contra no
  have high (v : Fin n) (hv : v ∈ actualHigh G) : G.trianglesAt v ≤ 12 := by
    by_contra bad
    exact no ⟨v,hv,by omega⟩
  have tot := rankSum77 G _ size inj low high
  obtain ⟨t,sum⟩ := P.highCongruence
  omega

theorem originalOfAtMostFourPaid (P : LoneTipPair G) (q : triangleValueCount G = 13)
    (h : G.highCount = 11) (few : (paid (physicalOfLone P h)).card ≤ 4) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  obtain ⟨f,fh,large⟩ := P.largeRank q h
  have off : f ≠ P.hub := by
    intro eq
    rw [eq] at large
    have cap := P.hubBound h few
    omega
  have fu : f ∈ (physicalOfLone P h).U := Finset.mem_erase.mpr ⟨off,fh⟩
  by_contra no
  have upper := residualTwelve (frameOfLone P q h) no few f fu
  omega

#print axioms rankSum77
#print axioms LoneTipPair.largeRank
#print axioms originalOfAtMostFourPaid
end Formal384b.H11SinglePendant
