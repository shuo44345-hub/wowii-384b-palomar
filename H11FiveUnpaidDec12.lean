module

public import H11FiveDenseDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n} {F : Physical G}

/-- At least five of the ten nonhub high vertices touching the hub
    suffice. Neither the pattern of these contacts nor the original
    ranks within either side of the partition are prescribed. -/
theorem originalOfAtMostFiveUnpaid (A : Frame F) (small : (unpaid F).card ≤ 5) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  by_cases few : (unpaid F).card ≤ 4
  · exact originalOfAtMostFourUnpaid A few
  by_contra no
  exact Five.Case.impossible (G := G) ⟨F,A,by omega,no⟩

theorem nativeAtMostFiveUnpaid (P : LoneTipPair G)
    (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (small : (((actualHigh G).erase P.hub).filter
      (fun x => G.adj x P.hub ≠ true)).card ≤ 5) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  obtain ⟨S,ok,seven,gm⟩ := originalOfAtMostFiveUnpaid (frameOfLone P q h) small
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms originalOfAtMostFiveUnpaid
#print axioms nativeAtMostFiveUnpaid
end Formal384b.H11SinglePendant
