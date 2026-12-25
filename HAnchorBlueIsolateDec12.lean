module

public import HAnchorBlueRanksDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}
namespace Blue
variable (F : Blue S f g)
include F

theorem capNoAnchor (empty : S.X.card = 0) (z : Fin n) (zb : z ∈ B) :
    edgeCount G (nbr G A z) ≤ 8 := by
  let D := ({p,q} : Nodes n) ∪ F.R
  have cnt := Finset.card_union_le ({p,q} : Nodes n) F.R
  rw [F.rSize,show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at cnt
  have four : D.card ≤ 4 := cnt
  have cost := edgeBound G D
  have prod := Nat.mul_le_mul four (show D.card-1 ≤ 3 by omega)
  have k0 := Finset.card_le_card F.kx
  obtain ⟨L,la,free,both,edges⟩ := S.crowdedLink z zb D (by
    intro x _ out
    refine ⟨fun h => out (Finset.mem_union.mpr (Or.inl h)),?_⟩
    intro xe
    have xr : x ∉ F.R := fun h => out (Finset.mem_union.mpr (Or.inr h))
    have h := Finset.card_pos.mpr ⟨x,show x ∈ S.E \ F.R from Finset.mem_sdiff.mpr ⟨xe,xr⟩⟩
    have le := F.uncovered
    omega)
  let C := crowd G A B L
  let J := C.filter (fun y => degreeOn G L y = 3)
  have fc : f ∉ C := by
    intro h
    have d : degreeOn G A f = 3 := (Finset.mem_filter.mp h).2.1
    have d' := F.fA
    omega
  have fj : f ∉ J := fun h => fc (Finset.mem_filter.mp h).1
  have cb : C ⊆ B := Finset.filter_subset _ _
  have jc : J ⊆ C := Finset.filter_subset _ _
  have thin (y : Fin n) (yc : y ∈ C) : Thin G A y := by
    apply F.thin (cb yc)
    rw [Finset.card_eq_zero.mp empty]
    exact Finset.notMem_empty _
  have capC := S.cap (insert f C) 4 (Finset.insert_subset (S.bHigh F.fb) (cb.trans S.bHigh)) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with e | h
    · subst y; exact F.fLow.trans (by decide)
    · exact (crowdRanks la free y h (thin y h)).1)
  have capJ := S.cap (insert f J) 2
    (Finset.insert_subset (S.bHigh F.fb) (jc.trans (cb.trans S.bHigh))) (by
      intro y hy
      rcases Finset.mem_insert.mp hy with e | h
      · subst y; exact F.fLow
      · exact (crowdRanks la free y (jc h) (thin y (jc h))).2 (Finset.mem_filter.mp h).2)
  rw [Finset.card_insert_of_notMem fc] at capC
  rw [Finset.card_insert_of_notMem fj] at capJ
  have pay : 2 * L.card.choose 2 ≤ C.card + 2 * J.card := both.charge la
  by_contra no
  have choose : 3 ≤ L.card.choose 2 := Nat.choose_le_choose 2 (show 3 ≤ L.card by omega)
  omega

theorem capOneAnchor (one : S.L.card = 1) : edgeCount G (A \ S.L) ≤ m+2 := by
  let P : Nodes n := {p,q}
  let D := (P \ S.L) ∪ S.E
  have le := F.eThree
  have lp : S.L ⊆ P := Finset.filter_subset _ _
  have size := Finset.card_sdiff_add_card_eq_card lp
  rw [show P.card = 2 by simp [P,S.ne]] at size
  have few : D.card ≤ 4 := by
    have pay := Finset.card_union_le (P \ S.L) S.E
    unfold D
    omega
  have m6 := S.width
  have asz := Finset.card_sdiff_add_card_eq_card S.la
  rw [S.aSize] at asz
  have h := sparseFour G (A \ S.L) D (by omega) few (by
    intro x hx xd
    obtain ⟨xa,xl⟩ := Finset.mem_sdiff.mp hx
    have thin := S.a_thin x xa
      (fun xp => xd (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨xp,xl⟩))))
      (fun xe => xd (Finset.mem_union.mpr (Or.inr xe)))
    exact thin.internal (S.cut.apart.mono Finset.sdiff_subset (Finset.Subset.refl _)))
  omega

theorem seesPool {z : Fin n} (zv : z ∈ F.V) {x : Fin n} (zx : G.adj z x = true)
    (xb : x ∉ B) : x ∈ A \ S.L := by
  have zb := F.vb zv
  have hi := S.highOnly (S.bHigh zb) (S.bOff zb) _ zx
  rw [← S.cut.cover] at hi
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hi).resolve_right xb,
    fun xl => F.vx zv (S.light xl zb ((G.symm _ _).trans zx))⟩

theorem isolate (z : Fin n) (zv : z ∈ F.V) (iso : degreeOn G B z = 0) :
    G.trianglesAt z ≤ 2*m-4 := by
  have sub : nbr G Finset.univ z ⊆ nbr G A z := by
    intro x hx
    have zx := (Finset.mem_filter.mp hx).2
    have out : x ∉ B := by
      intro xb
      have pos : 0 < degreeOn G B z := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨xb,zx⟩⟩
      omega
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (F.seesPool zv zx out)).1,zx⟩
  rw [trueRank]
  have le := edgeMono G sub
  have wide := S.width
  by_cases empty : S.X.card = 0
  · have low := F.capNoAnchor empty z (F.vb zv)
    omega
  have one := F.lOne
  have width := F.width
  have cap := F.capOneAnchor (by omega)
  have down : nbr G A z ⊆ A \ S.L := fun _ h =>
    F.seesPool zv (Finset.mem_filter.mp h).2 (S.cut.toRule.out (Finset.mem_filter.mp h).1)
  have pay := edgeMono G down
  omega

end Blue
#print axioms Blue.capNoAnchor
#print axioms Blue.capOneAnchor
#print axioms Blue.isolate
end Formal384b.Anchored
