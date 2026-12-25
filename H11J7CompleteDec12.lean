module

public import H11J7PairEndDec12
public import H11J7TripleEndDec12
public import H11J7QuadEndDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n} {F : Physical G}

theorem Seven.Counter.impossible (B : Seven.Counter G) : False := by
  have r := B.threeBare
  have m := B.sizes.2.2
  have room := B.room
  by_cases three : B.M.card = 3
  · obtain ⟨C,⟨P⟩⟩ := B.orientTriple three
    exact P.eliminate
  have q : B.Quad := ⟨by omega,by omega⟩
  exact q.eliminate

theorem originalOfSevenContacts (A : Frame F) (f : Fin n) (fu : f ∈ F.U)
    (many : 7 ≤ degreeOn G F.U f) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  by_cases large : 8 ≤ degreeOn G F.U f
  · exact originalOfAtMostOneMiss A f fu (atMostOneOfDense F f fu large)
  by_contra no
  obtain ⟨B⟩ := Seven.extract A f fu (by omega) no
  exact B.impossible

theorem nativeSevenContacts (P : LoneTipPair G) (q : triangleValueCount G = 13)
    (h : G.highCount = 11) (f : Fin n) (off : f ≠ P.hub)
    (many : 7 ≤ degreeOn G ((actualHigh G).erase P.hub) f) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have floor : 3 ≤ G.degree f := by
    have low := degreeLower G f (nbr G ((actualHigh G).erase P.hub) f)
      (fun _ h => (Finset.mem_filter.mp h).2)
    exact (show 3 ≤ 7 by decide).trans (many.trans low)
  have fu : f ∈ (physicalOfLone P h).U := Finset.mem_erase.mpr ⟨off,(memHigh G _).mpr floor⟩
  obtain ⟨S,ok,seven,gm⟩ := originalOfSevenContacts (frameOfLone P q h) f fu many
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

theorem nativeTenOrFourteenAll (P : LoneTipPair G) (q : triangleValueCount G = 13)
    (h : G.highCount = 11) (f : Fin n) (off : f ≠ P.hub)
    (high : 14 ≤ G.trianglesAt f ∨ (10 ≤ G.trianglesAt f ∧ G.adj f P.hub ≠ true)) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  by_cases many : 7 ≤ degreeOn G ((actualHigh G).erase P.hub) f
  · exact nativeSevenContacts P q h f off many
  · exact nativeTenOrFourteen P q h f off (by omega) high

theorem residualTwelve (A : Frame F)
    (no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7)
    (few : (paid F).card ≤ 4) (f : Fin n) (fu : f ∈ F.U) : G.trianglesAt f ≤ 12 := by
  have small : degreeOn G F.U f ≤ 6 := by
    by_contra large
    exact no (originalOfSevenContacts A f fu (by omega))
  have edges : edgeCount G (nbr G F.U f) ≤ 9 :=
    ((Link.sparseLink A no f fu).bound (show (nbr G F.U f).card ≤ 7 from
      small.trans (by decide))).trans (Link.belowSeven _ small)
  rw [splitHubRank G F.U F.s f F.hubOut fu (A.support f fu)]
  by_cases fp : G.adj f F.s = true
  · have sub : nbr G (nbr G F.U f) F.s ⊆ (paid F).erase f := by
      intro z hz
      obtain ⟨zn,sz⟩ := Finset.mem_filter.mp hz
      obtain ⟨zu,fz⟩ := Finset.mem_filter.mp zn
      exact Finset.mem_erase.mpr ⟨(edgeNe G fz).symm,(paidIff F z zu).mpr ((G.symm _ _).trans sz)⟩
    have upper := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem ((paidIff F f fu).mpr fp)] at upper
    rw [if_pos fp]
    change _ + (nbr G (nbr G F.U f) F.s).card ≤ 12
    omega
  · rw [if_neg fp]
    omega

#print axioms Seven.Counter.impossible
#print axioms originalOfSevenContacts
#print axioms nativeSevenContacts
#print axioms nativeTenOrFourteenAll
#print axioms residualTwelve
end Formal384b.H11SinglePendant
