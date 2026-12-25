module

public import H11StrictReserveDec12
public import H11ShortLowDec12

@[expose] public section

namespace Formal384b.Q15Independent
open H11Reserve H11Strict H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n}

theorem contactCap (G : Graph n) (a b : Fin n)
    (da : G.degree a = 2) (db : G.degree b = 2) (ne : a ≠ b)
    (credit : Short G a ∨ ∃ s, 3 ≤ G.degree s ∧ G.adj a s = true ∧ G.adj b s = true) :
    (H11Reserve.touches G {a,b}).card ≤ 3 := by
  let L : Finset (Fin n) := {a,b}
  have size : L.card = 2 := by simp [L,ne]
  have cost := costBound G L (by simp [L,da,db])
  change (H11Reserve.touches G L).card ≤ 3
  rcases credit with ⟨_,y,ay,dy⟩ | ⟨s,sh,aa,bb⟩
  · have pos := Finset.card_pos.mpr ⟨a,shortMem G L a y (by simp [L]) da dy ay⟩
    omega
  have many : 2 ≤ degreeOn G L s := Finset.one_lt_card.mpr
    ⟨a,Finset.mem_filter.mpr ⟨by simp [L],(G.symm _ _).trans aa⟩,
     b,Finset.mem_filter.mpr ⟨by simp [L],(G.symm _ _).trans bb⟩,ne⟩
  have pos := Finset.card_pos.mpr ⟨s,contactMem G L s sh 2 (by decide) many⟩
  omega

theorem strictPair (G : Graph n) (q : 15 ≤ triangleValueCount G) (h : G.highCount = 13)
    (a b : Fin n) (da : G.degree a = 2) (db : G.degree b = 2)
    (ne : a ≠ b) (apart : G.adj a b = false)
    (credit : Short G a ∨ ∃ s, G.adj a s = true ∧ G.adj b s = true) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n-8) ∧
      gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have condition : Short G a ∨ ∃ s, 3 ≤ G.degree s ∧ G.adj a s = true ∧ G.adj b s = true := by
    rcases credit with short | ⟨s,aa,bb⟩
    · exact Or.inl short
    by_cases hi : 3 ≤ G.degree s
    · exact Or.inr ⟨s,hi,aa,bb⟩
    exact Or.inl ⟨da,s,aa,by omega⟩
  have cap := contactCap G a b da db ne condition
  have cnt : ({a,b} : Finset (Fin n)).card = 2 := by simp [ne]
  obtain ⟨T,ok,size,gm⟩ := strictReserve G (by omega) {a,b} (by simp [da,db])
    (by simp [G.loopless,apart,G.symm b a]) (by omega)
  have co := cardinal_complement T
  have upper := G.triangleValueCount_le_highCount_add_two
  exact ⟨⟨complement T,(omittable_complement_iff G T).mp ok,by omega⟩,by omega⟩

/-- Any pair of degree-two vertices sharing a neighbor and not adjacent
    to each other yields the original bound at h=13, q=15. -/
theorem shared (G : Graph n) (q : 15 ≤ triangleValueCount G) (h : G.highCount = 13)
    (a b s : Fin n) (da : G.degree a = 2) (db : G.degree b = 2)
    (ne : a ≠ b) (apart : G.adj a b = false)
    (as' : G.adj a s = true) (bs : G.adj b s = true) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n-8) ∧
      gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 :=
  strictPair G q h a b da db ne apart (Or.inr ⟨s,as',bs⟩)

#print axioms strictPair
#print axioms shared
end Formal384b.Q15Independent
