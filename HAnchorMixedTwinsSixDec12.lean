module

public import HAnchorMixedRootsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem bigCenterSix (six : m = 6) (C : Nodes n) (ca : C ⊆ A) (size : C.card = 5)
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.adj i j = true)
    (b : Fin n) (bb : b ∈ B) (i : Fin n) (ic : i ∈ C) (off : i ∉ ({p,q} : Nodes n))
    (miss : G.adj b i ≠ true) :
    edgeCount G (C ∪ B.erase b) = G.trianglesAt i + 9 := by
  let N := C ∪ B.erase b
  have ia := ca ic
  have inside : C.erase i ⊆ nbr G A i := by
    intro j h
    obtain ⟨ji,jc⟩ := Finset.mem_erase.mp h
    exact Finset.mem_filter.mpr ⟨ca jc,cl i ic j jc ji.symm⟩
  have outside : nbr G B i ⊆ B.erase b := by
    intro j h
    obtain ⟨jb,ij⟩ := Finset.mem_filter.mp h
    exact Finset.mem_erase.mpr ⟨by intro e; subst j; exact miss ((G.symm _ _).trans ij),jb⟩
  have dim : (B.erase b).card = 5 := by rw [Finset.card_erase_of_mem bb,S.bSize,six]
  have d : (C.erase i).card = 4 := by rw [Finset.card_erase_of_mem ic,size]
  have low := Finset.card_le_card inside
  have high := Finset.card_le_card outside
  have strict : (nbr G A i).card < (nbr G B i).card := S.strictA i ia off
  have eq : C.erase i = nbr G A i := Finset.eq_of_subset_of_card_le inside (by omega)
  have dg : G.degree i = 9 := by
    rw [S.total (S.aHigh ia) off]
    change (nbr G A i).card + (nbr G B i).card = 9
    omega
  have dimN : N.card = 10 := by
    unfold N
    rw [Finset.card_union_of_disjoint (S.cut.apart.mono ca (Finset.erase_subset _ _)),size,dim]
  have ic' : i ∈ N := Finset.mem_union.mpr (Or.inl ic)
  have inc : nbr G Finset.univ i ⊆ N.erase i := by
    intro j h
    have ij := (Finset.mem_filter.mp h).2
    have hi := S.highOnly (S.aHigh ia) off j ij
    rw [← S.cut.cover] at hi
    refine Finset.mem_erase.mpr ⟨(edgeNe G ij).symm,Finset.mem_union.mpr ?_⟩
    rcases Finset.mem_union.mp hi with ja | jb
    · have jc : j ∈ C.erase i := by rw [eq]; exact Finset.mem_filter.mpr ⟨ja,ij⟩
      exact Or.inl (Finset.mem_erase.mp jc).2
    exact Or.inr (outside (Finset.mem_filter.mpr ⟨jb,ij⟩))
  have all : nbr G Finset.univ i = N.erase i := Finset.eq_of_subset_of_card_le inc (by
    change _ ≤ degreeOn G Finset.univ i
    rw [degreeAll,dg,Finset.card_erase_of_mem ic',dimN])
  have same : nbr G N i = nbr G Finset.univ i := by
    ext j
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩,
      fun h => Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (inc h)).2,(Finset.mem_filter.mp h).2⟩⟩
  have nine : degreeOn G N i = 9 := by
    change (nbr G N i).card = 9
    rw [same,all,Finset.card_erase_of_mem ic',dimN]
  change edgeCount G N = _
  rw [H11Strict.edgeErase G ic',trueRank,all,nine]

theorem noFiveByTight (six : m = 6) (C : Nodes n) (ca : C ⊆ A) (size : C.card = 5)
    (cl : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.adj i j = true)
    (b : Fin n) (bt : b ∈ S.T) (r : Fin n) (rp : r ∈ ({p,q} : Nodes n))
    (rb : G.adj r b = true) : False := by
  let K := (nbr G A b).erase r
  let U := C \ {p,q}
  have bs : (nbr G A b).card = 2 := (Finset.mem_filter.mp bt).2
  have ks : K.card = 1 := by
    have rn : r ∈ nbr G A b := Finset.mem_filter.mpr ⟨S.cut.left rp,(G.symm _ _).trans rb⟩
    unfold K
    rw [Finset.card_erase_of_mem rn,bs]
  have l : C.card ≤ U.card + ({p,q} : Nodes n).card := Finset.card_le_card_sdiff_add_card
  have l' : U.card ≤ (U \ K).card + K.card := Finset.card_le_card_sdiff_add_card
  rw [show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at l
  have cost (i : Fin n) (ih : i ∈ U \ K) :
      i ∈ actualHigh G ∧ edgeCount G (C ∪ B.erase b) = G.trianglesAt i + 9 := by
    obtain ⟨iu,ik⟩ := Finset.mem_sdiff.mp ih
    obtain ⟨ic,ip⟩ := Finset.mem_sdiff.mp iu
    exact ⟨S.aHigh (ca ic),S.bigCenterSix six C ca size cl b (S.tb bt) i ic ip
      (fun bi => ik (Finset.mem_erase.mpr ⟨fun e => ip (e.symm ▸ rp),
        Finset.mem_filter.mpr ⟨ca ic,bi⟩⟩))⟩
  obtain ⟨i,ih,j,jh,ij⟩ := Finset.one_lt_card.mp (show 1 < (U \ K).card by omega)
  obtain ⟨hi,eq⟩ := cost i ih
  obtain ⟨hj,eq'⟩ := cost j jh
  exact ij (S.C.unique hi hj (by omega))

end Solo
#print axioms Solo.bigCenterSix
#print axioms Solo.noFiveByTight
end Formal384b.Anchored
