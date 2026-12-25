module

public import H11NineFrameDec12

@[expose] public section

namespace Formal384b.H11Carry.Choice
open H11SinglePendant H11Rank H11Reserve Q13Nine
variable {n : Nat} {G : Graph n} (C : Choice G)

theorem sixEdges (G : Graph n) (N : Finset (Fin n)) (small : N.card ≤ 4) :
    edgeCount G N ≤ 6 := by
  have bound (y : Fin n) (yn : y ∈ N) : degreeOn G N y ≤ 3 := by
    have sub : N.filter (fun v => G.adj y v = true) ⊆ N.erase y := by
      intro v hv
      obtain ⟨vn,yv⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_erase.mpr ⟨(edgeNe G yv).symm,vn⟩
    have cap := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem yn] at cap
    unfold degreeOn
    omega
  have hand := Finset.sum_le_sum bound
  rw [twiceEdges,constantCount] at hand
  omega

theorem rootEight (X : Finset (Fin n)) (xu : X ⊆ C.U) (six : 6 ≤ X.card)
    (z : Fin n) (zh : z ∈ C.H) (zf : z ∉ C.F) : G.trianglesAt z ≤ 8 := by
  have xh := Finset.Subset.trans xu (Finset.Subset.trans C.uf C.sub)
  have zx : z ∉ X := fun h => zf (C.uf (xu h))
  have remain : z ∈ C.H \ X := Finset.mem_sdiff.mpr ⟨zh,zx⟩
  have sub : nbr G C.H z ⊆ (C.H \ X).erase z := by
    intro y hy
    obtain ⟨yh,zy⟩ := Finset.mem_filter.mp hy
    have out : y ∉ X := fun yx => zf (C.restricted (xu yx) ((G.symm _ _).trans zy))
    exact Finset.mem_erase.mpr ⟨(edgeNe G zy).symm,Finset.mem_sdiff.mpr ⟨yh,out⟩⟩
  have small := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem remain,Finset.card_sdiff_of_subset xh,C.size] at small
  have low := sixEdges G (nbr G C.H z) (by omega)
  have cost := C.highCap z zh
  change G.trianglesAt z ≤ edgeCount G (nbr G C.H z) + 2 at cost
  omega

theorem limit : (C.U.filter (fun x => freeRank G C.F x ≤ 7)).card ≤ 5 := by
  let X := C.U.filter (fun x => freeRank G C.F x ≤ 7)
  have xu : X ⊆ C.U := Finset.filter_subset _ _
  have xf : X ⊆ C.F := Finset.Subset.trans xu C.uf
  have xh : X ⊆ C.H := Finset.Subset.trans xf C.sub
  by_contra many
  have six : 6 ≤ X.card := Nat.lt_of_not_ge many
  have sub : insert C.a (insert C.b X) ⊆ C.H := Finset.insert_subset C.ha (Finset.insert_subset C.hb xh)
  have bound (y : Fin n) (hy : y ∈ insert C.a (insert C.b X)) : G.trianglesAt y ≤ 8 := by
    rcases Finset.mem_insert.mp hy with rfl | rest
    · exact C.rootEight X xu six _ C.ha C.af
    rcases Finset.mem_insert.mp rest with rfl | yx
    · exact C.rootEight X xu six _ C.hb C.bf
    rw [C.exactRank y (xu yx)]
    exact Nat.le_trans (Finset.mem_filter.mp yx).2 (by decide)
  have cap := rankCapacity G C.H _ 7 C.sat.1 C.sat.2 sub bound
  have ax : C.a ∉ X := fun h => C.af (xf h)
  have bx : C.b ∉ X := fun h => C.bf (xf h)
  have abx : C.a ∉ insert C.b X := by simp [C.ab,ax]
  rw [Finset.card_insert_of_notMem abx,Finset.card_insert_of_notMem bx] at cap
  omega

theorem input : FreeWideInput G C.F C.U C.A := by
  refine ⟨C.nine,C.uf,C.active,?_,?_,?_,fun _ => C.limit⟩
  · intro x xu
    rw [←C.exactRank x xu]
    exact C.sat.2 x (C.sub (C.uf xu))
  · intro x xu y yu eq
    exact C.sat.1 (C.sub (C.uf xu)) (C.sub (C.uf yu))
      ((C.exactRank x xu).trans (eq.trans (C.exactRank y yu).symm))
  intro k
  apply rankCapacity G C.H _ k C.sat.1 C.sat.2
  · exact Finset.Subset.trans (Finset.filter_subset _ _) C.sub
  intro x hx
  obtain ⟨xf,le⟩ := Finset.mem_filter.mp hx
  exact (C.upper x xf).trans le

#print axioms limit
#print axioms input
end Formal384b.H11Carry.Choice
