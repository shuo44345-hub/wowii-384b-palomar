module

public import HEvenReserveDec12
public import Q15StrictPairReviewDec12

@[expose] public section

namespace Formal384b.EarMatching
open H11Reserve H11Strict.Even
variable {n : Nat}

/-- Any positive saving in the high-neighbor budget of independent
degree-two sites suffices if at least ten high vertices are still free.
No assumption on q, parity, connectedness or triangle support. -/
theorem strictCredit (G : Graph n) (L : Finset (Fin n))
    (two : ∀ a ∈ L, G.degree a = 2)
    (apart : ∀ a ∈ L, ∀ b ∈ L, G.adj a b ≠ true)
    (credit : (touches G L).card + 1 ≤ 2*L.card)
    (large : 2*L.card + 9 ≤ G.highCount) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - (triangleValueCount G+1)/2) ∧
      gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  have upper := G.triangleValueCount_le_highCount_add_two
  by_cases sat : G.highCount + 2 ≤ triangleValueCount G
  · let m := (triangleValueCount G+1)/2 - L.card - 1
    have width : 5 ≤ m := by unfold m; omega
    have free : (touches G L).card + 2*m ≤ G.highCount := by unfold m; omega
    obtain ⟨T,ok,size,gm⟩ := strictReserve G sat L two apart m width free
    have co := cardinal_complement T
    have exactSize : L.card + m + 1 = (triangleValueCount G + 1)/2 := by unfold m; omega
    exact ⟨⟨complement T,(omittable_complement_iff G T).mp ok,by omega⟩,by omega⟩
  exact independentLow G L two apart (by omega)

/-- Nonadjacent degree-two sites sharing any neighbor give the original
conclusion at every q ≥ 15, in arbitrary order and with no other structure. -/
theorem shared (G : Graph n) (large : 15 ≤ triangleValueCount G)
    (a b s : Fin n) (da : G.degree a = 2) (db : G.degree b = 2)
    (ne : a ≠ b) (apart : G.adj a b = false)
    (as' : G.adj a s = true) (bs : G.adj b s = true) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - (triangleValueCount G+1)/2) ∧
      gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  have condition : Short G a ∨ ∃ t, 3 ≤ G.degree t ∧ G.adj a t = true ∧ G.adj b t = true := by
    by_cases high : 3 ≤ G.degree s
    · exact Or.inr ⟨s,high,as',bs⟩
    exact Or.inl ⟨da,s,as',by omega⟩
  have cap := Q15Independent.contactCap G a b da db ne condition
  have cnt : ({a,b} : Finset (Fin n)).card = 2 := by simp [ne]
  have upper := G.triangleValueCount_le_highCount_add_two
  exact strictCredit G {a,b} (by simp [da,db]) (by simp [G.loopless,apart,G.symm b a])
    (by omega) (by omega)

#print axioms strictCredit
#print axioms shared
end Formal384b.EarMatching
