module

public import H12MergedRankWitness
public import H12RealRankTransport

@[expose] public section

namespace Formal384b.H12MergedOriginal
open H11Rank (induced)
open H12Profile1026Emitter (V degree holds)
open H12RealRank (relabel rankTransfer)
open H12TrueFin11TriangleRank (nativeRank)
open H12ExactKeeperClauses (FiveKeep)

def FiniteKeeper : Prop :=
  ∀ G : H12LexMinMatrix.Graph, (∀ i j, G i j = G j i) → (∀ i, G i i = false) →
    G 0 1 = true → (∀ x, 3 ≤ degree G x) → nativeRank G 1 < nativeRank G 0 → FiveKeep G

theorem finiteOfReject (reject : ∀ w, ¬ holds w H12Merged.full) : FiniteKeeper := by
  intro G sym loop adj mn gt
  by_contra no
  obtain ⟨w,h⟩ := H12Merged.reflectUnequal G sym loop adj mn gt no
  exact reject w h

theorem sevenFromStrict (proof : FiniteKeeper) {n : Nat} (G : Graph n) (H : Finset (Fin n)) (s z a b : Fin n)
    (hs : s ∈ H) (twelve : H.card = 12) (hz : z ∉ H)
    (sz : G.adj s z = true) (ha : a ∈ H.erase s) (hb : b ∈ H.erase s)
    (sa : G.adj s a = true) (sb : G.adj s b = true) (ab : G.adj a b = true)
    (mn : ∀ x ∈ H.erase s, 3 ≤ ((H.erase s).filter (fun y => G.adj x y = true)).card)
    (gt : (induced G (H.erase s)).trianglesAt b < (induced G (H.erase s)).trianglesAt a)
    :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  have ne : a ≠ b := by
    intro e
    subst b
    rw [G.loopless] at ab
    contradiction
  have eleven : (H.erase s).card = 11 := by
    rw [Finset.card_erase_of_mem hs,twelve]
  obtain ⟨r,r0,r1,all⟩ := H12PhysicalFiveLift.pinnedEnumeration
    (H.erase s) eleven a b ha hb ne
  let E := relabel G r
  have edge : E.adj 0 1 = true := by
    change G.adj (r 0) (r 1) = true
    rw [r0,r1]
    exact ab
  have low : ∀ i, 3 ≤ degree E.adj i := by
    intro i
    exact (mn (r i) ((all _).mpr ⟨i,rfl⟩)).trans
      (le_of_eq (H12OriginalCommonSix.degreeTransfer G (H.erase s) r all i).symm)
  have high : nativeRank E.adj 1 < nativeRank E.adj 0 := by
    change (relabel G r).trianglesAt 1 < (relabel G r).trianglesAt 0
    rw [rankTransfer G (H.erase s) r all,rankTransfer G (H.erase s) r all,r0,r1]
    exact gt
  have keep := proof E.adj E.symm E.loopless edge low high
  obtain ⟨D,dc,sub,hit,covered⟩ :=
    H12PhysicalFiveLift.actualFive G.adj (H.erase s) r all keep
  have buddy : ∃ t ∈ D, G.adj s t = true := by
    rcases hit with h | h
    · exact ⟨r 0,h,by rw [r0]; exact sa⟩
    · exact ⟨r 1,h,by rw [r1]; exact sb⟩
  exact H12ZeroCubicFiniteTransferDec12.sevenFromActualFive G H D s z
    hs twelve hz sz dc sub buddy covered


/-- The input to the relabeling is the actual residual graph. A real
    strict rank comparison is recovered by orienting the supplied edge. -/
theorem sevenFromUnequal (proof : FiniteKeeper) {n : Nat} (G : Graph n) (H : Finset (Fin n))
    (s z a b : Fin n) (hs : s ∈ H) (twelve : H.card = 12) (hz : z ∉ H)
    (sz : G.adj s z = true) (ha : a ∈ H.erase s) (hb : b ∈ H.erase s)
    (sa : G.adj s a = true) (sb : G.adj s b = true) (ab : G.adj a b = true)
    (mn : ∀ x ∈ H.erase s, 3 ≤ H11Rank.degreeOn G (H.erase s) x)
    (ne : (induced G (H.erase s)).trianglesAt a ≠ (induced G (H.erase s)).trianglesAt b) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact sevenFromStrict proof G H s z b a hs twelve hz sz hb ha sb sa
      ((G.symm b a).trans ab) mn lt
  · exact sevenFromStrict proof G H s z a b hs twelve hz sz ha hb sa sb ab mn gt

#print axioms Formal384b.H12MergedOriginal.finiteOfReject
#print axioms Formal384b.H12MergedOriginal.sevenFromUnequal
end Formal384b.H12MergedOriginal
