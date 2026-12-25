module

public import H11HighRanksDec12
public import H11FiveUnpaidDec12

@[expose] public section

/-! The two payment ranges meet exactly: either at most five
nonhub high vertices miss the hub, or at most four see it. -/
namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n}

theorem originalOfLoneTipPair (P : LoneTipPair G)
    (q : triangleValueCount G = 13) (h : G.highCount = 11) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  let F := physicalOfLone P h
  by_cases small : (unpaid F).card ≤ 5
  · exact originalOfAtMostFiveUnpaid (frameOfLone P q h) small
  have few : (paid F).card ≤ 4 := by
    unfold paid
    rw [Finset.card_sdiff_of_subset (unpaidIn F),F.ten]
    omega
  exact originalOfAtMostFourPaid P q h few

/-- Native conclusion on the original graph of arbitrary order.
Only the lone degree-two pair, q and h are supplied. -/
theorem nativeLoneTipPair (P : LoneTipPair G)
    (q : triangleValueCount G = 13) (h : G.highCount = 11) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
     gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  obtain ⟨S,ok,seven,gm⟩ := originalOfLoneTipPair P q h
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms originalOfLoneTipPair
#print axioms nativeLoneTipPair
end Formal384b.H11SinglePendant
