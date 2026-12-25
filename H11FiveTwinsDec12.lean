module

public import H11FivePrivateDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Five
open H11Rank
variable {n : Nat} {G : Graph n}
open Cycle
namespace Case
variable (B : Case G)

theorem singleL {i j k : Fin n} (il : i ∈ B.L) (jt : j ∈ B.T) (kt : k ∈ B.T)
    (ij : G.adj i j = true) (ik : G.adj i k = true) : j = k :=
  Finset.card_le_one.mp (show (nbr G B.T i).card ≤ 1 from (Finset.mem_filter.mp il).2.le)
    j (Finset.mem_filter.mpr ⟨jt,ij⟩) k (Finset.mem_filter.mpr ⟨kt,ik⟩)

theorem twins (nz : B.Z.card = 0) {i j : Fin n} (il : i ∈ B.L) (jl : j ∈ B.L)
    (ij : G.adj i j = true) : nbr G B.P i ⊆ nbr G B.P j := by
  intro q hq
  obtain ⟨qp,iq⟩ := Finset.mem_filter.mp hq
  have qi := (G.symm q i).trans iq
  have two : 1 < (nbr G B.L q).card := (B.allL nz q qp).ge
  have kex : ∃ k ∈ nbr G B.L q, i ≠ k := by
    obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp two
    by_cases ix : i = x
    · exact ⟨y,hy,ix.symm ▸ xy⟩
    exact ⟨x,hx,ix⟩
  obtain ⟨k,hk,ne⟩ := kex
  obtain ⟨kl,qk⟩ := Finset.mem_filter.mp hk
  have ik := B.lc nz qp il kl ne qi qk
  have jk := B.singleL il (Finset.mem_filter.mp jl).1 (Finset.mem_filter.mp kl).1 ij ik
  subst k
  exact Finset.mem_filter.mpr ⟨qp,(G.symm _ _).trans qk⟩

theorem twinRank {i j : Fin n} (il : i ∈ B.L) (jl : j ∈ B.L)
    (ij : G.adj i j = true) (sub : nbr G B.P i ⊆ nbr G B.P j) :
    G.trianglesAt i = edgeCount G (nbr G B.P i) + (nbr G B.P i).card := by
  have it := (Finset.mem_filter.mp il).1
  have jt := (Finset.mem_filter.mp jl).1
  have off : j ∉ nbr G B.P i := fun h => B.pt (Finset.mem_filter.mp h).1 jt
  have lk : nbr G B.U i = insert j (nbr G B.P i) := by
    ext t
    constructor
    · intro h
      obtain ⟨tu,e⟩ := Finset.mem_filter.mp h
      apply Finset.mem_insert.mpr
      by_cases tt : t ∈ B.T
      · exact Or.inl (B.singleL il tt jt e ij)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨tu,tt⟩,e⟩)
    · intro h
      apply Finset.mem_filter.mpr
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨B.tu jt,ij⟩
      · exact ⟨B.pu (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have eq : degreeOn G (nbr G B.P i) j = (nbr G B.P i).card := by
    unfold degreeOn
    rw [Finset.filter_eq_self.mpr (fun _ h => (Finset.mem_filter.mp (sub h)).2)]
  rw [splitHubRank G B.U B.F.s i B.F.hubOut (B.tu it) (B.A.support i (B.tu it)),
      if_neg (Finset.mem_filter.mp it).2,Nat.add_zero,lk,edgeInsert G _ j off,eq]

theorem blind : 1 ≤ B.Z.card := by
  by_contra bad
  have nz : B.Z.card = 0 := by omega
  obtain ⟨p,pp⟩ := Finset.card_pos.mp (show 0 < B.P.card by rw [B.size]; decide)
  have two : 1 < (nbr G B.L p).card := (B.allL nz p pp).ge
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨il,pi⟩ := Finset.mem_filter.mp hi
  obtain ⟨jl,pj⟩ := Finset.mem_filter.mp hj
  have ij := B.lc nz pp il jl ne pi pj
  have ji := (G.symm j i).trans ij
  have sub := B.twins nz il jl ij
  have rev := B.twins nz jl il ji
  have eq := Finset.Subset.antisymm sub rev
  apply ne
  apply (rankFacts B.A).1 (B.tu (Finset.mem_filter.mp il).1) (B.tu (Finset.mem_filter.mp jl).1)
  rw [B.twinRank il jl ij sub,B.twinRank jl il ji rev,eq]

#print axioms blind
end Case
end Formal384b.H11SinglePendant.Five
