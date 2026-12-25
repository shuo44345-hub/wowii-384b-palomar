module

public import H11FiveSparseDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Five
open H11Rank
variable {n : Nat} {G : Graph n}
open Cycle
namespace Case
variable (B : Case G)

theorem eightCover (d : B.D = 8) : ∃ q ∈ B.P,
    ∀ p ∈ B.P, B.d p ≤ 2 → p = q ∨ G.adj p q = true := by
  obtain ⟨z,s,e,_,tight⟩ := B.eight d
  obtain ⟨a,az⟩ := Finset.card_pos.mp (show 0 < B.Z.card by omega)
  have ap := (Finset.mem_filter.mp az).1
  have split (p : Fin n) (pp : p ∈ B.P) (low : B.d p ≤ 2) : p = a ∨ p ∈ B.E := by
    have ne : B.d p ≠ 1 := by
      intro one
      have pos : 0 < B.S.card := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨pp,one⟩⟩
      omega
    by_cases blind : B.d p = 0
    · exact Or.inl (Finset.card_le_one.mp z.le p (Finset.mem_filter.mpr ⟨pp,blind⟩) a az)
    exact Or.inr (Finset.mem_filter.mpr ⟨pp,by omega⟩)
  by_cases pos : 0 < B.E.card
  · obtain ⟨b,be⟩ := Finset.card_pos.mp pos
    have a3 := B.zlarge a az (tight (by omega))
    have b1 := B.efloor b be
    obtain ⟨q,qp,hqa,hqb⟩ := B.overlap a b ap (Finset.mem_filter.mp be).1 (by omega)
    refine ⟨q,qp,?_⟩
    intro p pp low
    rcases split p pp low with eq|pe
    · exact eq.symm ▸ hqa
    · exact (Finset.card_le_one.mp e p pe b be).symm ▸ hqb
  refine ⟨a,ap,?_⟩
  intro p pp low
  exact Or.inl ((split p pp low).resolve_right (fun pe => pos (Finset.card_pos.mpr ⟨p,pe⟩)))

theorem adjacentM (d : B.D = 8) (i : Fin n) (im : i ∈ B.M)
    (j : Fin n) (jm : j ∈ B.M) (ij : i ≠ j) : G.adj i j = true := by
  obtain ⟨q,qp,cover⟩ := B.eightCover d
  obtain ⟨it,di⟩ := Finset.mem_filter.mp im
  obtain ⟨jt,dj⟩ := Finset.mem_filter.mp jm
  by_contra off
  exact B.pick it jt qp ij off (by omega) (by omega) (fun p pp h => cover p pp (B.blockSmall h))

theorem countsEight (d : B.D = 8) : B.M.card = 3 ∧ B.L.card = 2 := by
  have m3 := (B.eight d).2.2.2.1
  obtain ⟨i,im⟩ := Finset.card_pos.mp (show 0 < B.M.card by omega)
  have sub : B.M ⊆ touches G B.T i := by
    intro j jm
    apply Finset.mem_filter.mpr
    refine ⟨(Finset.mem_filter.mp jm).1,?_⟩
    by_cases eq : j = i
    · exact Or.inl eq
    exact Or.inr (B.adjacentM d i im j jm (Ne.symm eq))
  have cap := (Finset.card_le_card sub).trans (B.touch i (B.tu (Finset.mem_filter.mp im).1))
  have eq := B.charges.1
  omega

theorem compatible (d : B.D = 8) (p : Fin n) (pz : p ∈ B.Z) :
    ∃ i ∈ B.L, ∃ q ∈ B.P, G.adj i q = true ∧ G.adj p q = true := by
  have pp := (Finset.mem_filter.mp pz).1
  have p2 := B.zfloor p pz
  have l := (B.countsEight d).2
  by_contra no
  have limit (i : Fin n) (il : i ∈ B.L) : B.h i = 3 ∧ B.a p = 2 := by
    obtain ⟨it,di⟩ := Finset.mem_filter.mp il
    have dis : Disjoint (nbr G B.P i) (nbr G B.P p) := by
      apply Finset.disjoint_left.mpr
      intro q hi hp
      obtain ⟨qp,iq⟩ := Finset.mem_filter.mp hi
      exact no ⟨i,il,q,qp,iq,(Finset.mem_filter.mp hp).2⟩
    have sub : nbr G B.P i ∪ nbr G B.P p ⊆ B.P.erase p := by
      intro q hq
      rcases Finset.mem_union.mp hq with hi|hp
      · obtain ⟨qp,iq⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_erase.mpr ⟨?_,qp⟩
        intro eq
        subst q
        have pos : 0 < B.d p := Finset.card_pos.mpr
          ⟨i,Finset.mem_filter.mpr ⟨it,(G.symm _ _).trans iq⟩⟩
        have zero := (Finset.mem_filter.mp pz).2
        omega
      · obtain ⟨qp,pq⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_erase.mpr ⟨(edgeNe G pq).symm,qp⟩
    have cap := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem pp,B.size] at cap
    change B.a i + B.a p ≤ 4 at cap
    have eq := B.parts i
    have floor := B.tfloor i it
    omega
  have sub : B.L ⊆ B.rare := fun i h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,(limit i h).1⟩
  have lo := Finset.card_le_card sub
  have hi := B.rareCap
  have p3 := B.zlarge p pz (by omega)
  obtain ⟨i,il⟩ := Finset.card_pos.mp (show 0 < B.L.card by omega)
  have pl := (limit i il).2
  omega

theorem impossible (B : Case G) : False := by
  have d := B.left.1.resolve_right B.noTen
  obtain ⟨z,s,e,_,_⟩ := B.eight d
  obtain ⟨p,pz⟩ := Finset.card_pos.mp (show 0 < B.Z.card by omega)
  obtain ⟨i,il,q,qp,iq,pq⟩ := B.compatible d p pz
  obtain ⟨it,di⟩ := Finset.mem_filter.mp il
  have off : i ∉ B.M := by
    intro im
    have two := (Finset.mem_filter.mp im).2
    omega
  have single : degreeOn G B.S i ≤ B.S.card := Finset.card_filter_le _ _
  have double : degreeOn G B.E i ≤ B.E.card := Finset.card_filter_le _ _
  refine B.pickAvoid it qp (by omega) (by omega) ?_ ?_ ?_
  · rw [Finset.erase_eq_of_notMem off,(B.countsEight d).1,di]
  · rw [bitBy G i q iq,di]
  · intro r rz
    have rp := Finset.card_le_one.mp z.le r rz p pz
    exact Or.inr (rp.symm ▸ pq)

#print axioms impossible
end Case
end Formal384b.H11SinglePendant.Five
