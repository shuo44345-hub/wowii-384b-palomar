module

public import HAnchorMixedLightDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Mixed.Frame
variable {x u y z : Fin n} (D : Frame m G t p q x u y z A B)
include D

theorem tightRank (big : 7 ≤ m) {b} (bt : b ∈ D.toSolo.T ∩ D.toSolo.X) :
    G.trianglesAt b ≤ D.M := by
  obtain ⟨tb,bx⟩ := Finset.mem_inter.mp bt
  have bb := D.toSolo.tb tb
  obtain ⟨r,rl,only⟩ := D.toSolo.witness bx
  have ra := D.toSolo.la rl
  have rb := (Finset.mem_filter.mp (show b ∈ nbr G B r by rw [only]; simp)).2
  have br : G.adj b r = true := (G.symm _ _).trans rb
  let N := insert r (nbr G B b)
  have narrow : Thin G N b := by
    have force (v : Fin n) (bv : G.adj b v = true) (vo : v ∉ N) :
        v ∈ (nbr G A b).erase r := by
      have hi := D.toSolo.highOnly (D.toSolo.bHigh bb) (D.toSolo.bOff bb) v bv
      rw [← D.cut.cover] at hi
      have va : v ∈ A := (Finset.mem_union.mp hi).resolve_right
        (fun vb => vo (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨vb,bv⟩))))
      exact Finset.mem_erase.mpr ⟨fun e => vo (Finset.mem_insert.mpr (Or.inl e)),
        Finset.mem_filter.mpr ⟨va,bv⟩⟩
    have card := Finset.card_erase_of_mem (show r ∈ nbr G A b from Finset.mem_filter.mpr ⟨ra,br⟩)
    rw [show (nbr G A b).card = 2 from (Finset.mem_filter.mp tb).2] at card
    intro v w bv bw vo wo
    exact Finset.card_le_one.mp card.le v (force v bv vo) w (force w bw wo)
  have rm (v : Fin n) (vn : v ∈ N) (rv : G.adj r v = true) : False := by
    rcases Finset.mem_insert.mp vn with e | h
    · subst v; simp [G.loopless] at rv
    obtain ⟨vb,bv⟩ := Finset.mem_filter.mp h
    have hit : v ∈ nbr G B r := Finset.mem_filter.mpr ⟨vb,rv⟩
    rw [only,Finset.mem_singleton] at hit
    exact edgeNe G bv hit.symm
  have cover := FreeEar.count_active G N D.K (by
    intro v vn w wn vw
    have ne : v ≠ r := by intro e; subst v; exact rm w wn vw
    have ne' : w ≠ r := by intro e; subst w; exact rm v vn ((G.symm _ _).trans vw)
    obtain ⟨vb,bv⟩ := Finset.mem_filter.mp ((Finset.mem_insert.mp vn).resolve_left ne)
    obtain ⟨wb,bw⟩ := Finset.mem_filter.mp ((Finset.mem_insert.mp wn).resolve_left ne')
    have vx : v ∉ D.toSolo.X := fun h => edgeNe G bv
      (Finset.card_le_one.mp D.toSolo.anchorBound b bx v h)
    by_contra vk
    have vv : v ∈ D.V := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨vb,vx⟩,vk⟩
    exact edgeNe G bw (D.vThin vv b w ((G.symm _ _).trans bv) vw
      (D.cut.toRule.swap.out bb) (D.cut.toRule.swap.out wb)))
  have ek := edgeBound G D.K
  rw [D.kSize] at ek
  have pay := narrow.bound
  have sub : nbr G B b ⊆ B.erase b := by
    intro i hi
    obtain ⟨ib,bi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨(edgeNe G bi).symm,ib⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem bb,D.toSolo.bSize] at cap
  have ins : N.card ≤ (nbr G B b).card + 1 := Finset.card_insert_le _ _
  unfold M
  omega

end Mixed.Frame
#print axioms Mixed.Frame.lightRank
#print axioms Mixed.Frame.tightRank
end Formal384b.Anchored
