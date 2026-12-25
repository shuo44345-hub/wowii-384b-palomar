module

public import H11LinkBridgeDec12
public import H11LinkSevenDec12
public import H11BlindFiveDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {F : Physical G}

namespace Link

/-- Edge ceilings of an unresolved link on at most seven vertices. -/
def ceiling (k : Nat) : Nat :=
  if k ≤ 3 then 3 else if k = 4 then 5 else if k = 5 then 8 else
    if k = 6 then 9 else 11

theorem cap (k : Nat) : ceiling k ≤ 11 := by
  unfold ceiling
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

theorem floor (k : Nat) : 3 ≤ ceiling k := by
  unfold ceiling
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

theorem belowSeven (k : Nat) (small : k ≤ 6) : ceiling k ≤ 9 := by
  unfold ceiling
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> omega

theorem Sparse.bound {J : Nodes n} (sparse : Sparse G J) (size : J.card ≤ 7) :
    edgeCount G J ≤ ceiling J.card := by
  unfold ceiling
  split
  · rename_i h
    have up := Nat.mul_le_mul h (show J.card - 1 ≤ 2 by omega)
    have bound := edgeBound G J
    omega
  split
  · exact sparse.four (by assumption)
  split
  · exact sparse.five (by assumption)
  split
  · exact sparse.six (by assumption)
  · exact sparse.seven (by omega)

theorem paidBonus (f : Fin n) (fu : f ∈ F.U) (fp : G.adj f F.s = true)
    (many : 5 ≤ (unpaid F).card) :
    degreeOn G (nbr G F.U f) F.s ≤ 4 := by
  have sub : nbr G (nbr G F.U f) F.s ⊆ (paid F).erase f := by
    intro z hz
    obtain ⟨zn,sz⟩ := Finset.mem_filter.mp hz
    obtain ⟨zu,fz⟩ := Finset.mem_filter.mp zn
    exact Finset.mem_erase.mpr ⟨(edgeNe G fz).symm,(paidIff F z zu).mpr ((G.symm _ _).trans sz)⟩
  have upper := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem ((paidIff F f fu).mpr fp)] at upper
  unfold paid at upper
  rw [Finset.card_sdiff_of_subset (unpaidIn F),F.ten] at upper
  change (nbr G (nbr G F.U f) F.s).card ≤ 4
  omega

theorem residual (A : Frame F)
    (no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7)
    (f : Fin n) (fu : f ∈ F.U) :
    degreeOn G F.U f ≤ 7 ∧
      G.trianglesAt f ≤ ceiling (degreeOn G F.U f) +
        (if G.adj f F.s = true then 4 else 0) := by
  have small : degreeOn G F.U f ≤ 7 := by
    by_contra large
    exact no (originalOfAtMostOneMiss A f fu (atMostOneOfDense F f fu (by omega)))
  have bound : edgeCount G (nbr G F.U f) ≤ ceiling (degreeOn G F.U f) :=
    (sparseLink A no f fu).bound small
  have many : 5 ≤ (unpaid F).card := by
    by_contra few
    exact no (originalOfAtMostFourUnpaid A (by omega))
  refine ⟨small,?_⟩
  rw [splitHubRank G F.U F.s f F.hubOut fu (A.support f fu)]
  by_cases fp : G.adj f F.s = true
  · rw [if_pos fp,if_pos fp]
    exact Nat.add_le_add bound (paidBonus f fu fp many)
  · rw [if_neg fp,if_neg fp]
    exact Nat.add_le_add bound (Nat.le_refl _)

theorem rankThreshold (A : Frame F) (f : Fin n) (fu : f ∈ F.U)
    (high : ceiling (degreeOn G F.U f) + (if G.adj f F.s = true then 4 else 0) <
      G.trianglesAt f) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  by_contra no
  exact Nat.not_lt_of_ge (residual A no f fu).2 high

end Link

theorem nativeRankThreshold (P : LoneTipPair G) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (f : Fin n) (off : f ≠ P.hub)
    (high : Link.ceiling (degreeOn G ((actualHigh G).erase P.hub) f) +
      (if G.adj f P.hub = true then 4 else 0) < G.trianglesAt f) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have fh : 3 ≤ G.degree f := by
    by_contra small
    have low := G.trianglesAt_le_one_of_degree_le_two f (by omega)
    have lo := Link.floor (degreeOn G ((actualHigh G).erase P.hub) f)
    omega
  have fu : f ∈ (physicalOfLone P h).U := Finset.mem_erase.mpr ⟨off,(memHigh G _).mpr fh⟩
  obtain ⟨S,ok,seven,gm⟩ := Link.rankThreshold (frameOfLone P q h) f fu high
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

theorem nativeTwelveOrSixteen (P : LoneTipPair G) (q : triangleValueCount G = 13)
    (h : G.highCount = 11) (f : Fin n) (off : f ≠ P.hub)
    (high : 16 ≤ G.trianglesAt f ∨ (12 ≤ G.trianglesAt f ∧ G.adj f P.hub ≠ true)) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  apply nativeRankThreshold P q h f off
  have cap := Link.cap (degreeOn G ((actualHigh G).erase P.hub) f)
  rcases high with high | ⟨high,unpaid⟩
  · split <;> omega
  · rw [if_neg unpaid]
    omega

theorem nativeTenOrFourteen (P : LoneTipPair G) (q : triangleValueCount G = 13)
    (h : G.highCount = 11) (f : Fin n) (off : f ≠ P.hub)
    (small : degreeOn G ((actualHigh G).erase P.hub) f ≤ 6)
    (high : 14 ≤ G.trianglesAt f ∨ (10 ≤ G.trianglesAt f ∧ G.adj f P.hub ≠ true)) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  apply nativeRankThreshold P q h f off
  have cap := Link.belowSeven _ small
  rcases high with high | ⟨high,unpaid⟩
  · split <;> omega
  · rw [if_neg unpaid]
    omega

#print axioms Link.residual
#print axioms nativeRankThreshold
#print axioms nativeTwelveOrSixteen
#print axioms nativeTenOrFourteen
end Formal384b.H11SinglePendant
