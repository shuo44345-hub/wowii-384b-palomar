module

public import HAnchorBlueDec12
public import HAnchorSharedDec12
public import HAnchorClearDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}

theorem Solo.anchorBound (S : Solo m G t p q A B) : S.X.card ≤ 1 := by
  by_cases two : S.L.card = 2
  · exact S.singleAnchor two
  have le := S.x_le_l
  have size := S.lSize
  omega

namespace Blue
variable (F : Blue S f g)
include F

theorem kOne : F.K.card ≤ 1 := (Finset.card_le_card F.kx).trans S.anchorBound
theorem eThree : S.E.card ≤ 3 := by
  have cap := F.exposed
  have one := F.kOne
  omega
theorem tTwo : S.T.card ≤ 2 := by
  have size := F.kSize
  have le := F.kOne
  omega

theorem doubleLight (two : S.L.card = 2) : False := by
  have inside : S.E ⊆ F.R := by
    intro x xe
    obtain ⟨xp,z,zt,zx⟩ := Finset.mem_filter.mp xe
    by_cases h : z = f
    · subst z
      exact Finset.mem_filter.mpr ⟨S.ea xe,zx⟩
    have zx' := F.kx (Finset.mem_erase.mpr ⟨h,zt⟩)
    have m : x ∈ nbr G A z := Finset.mem_filter.mpr ⟨S.ea xe,zx⟩
    rw [S.sharedTight two z zx' zt] at m
    exact False.elim ((Finset.mem_sdiff.mp xp).2 m)
  have el := (Finset.card_le_card inside).trans F.rSize.le
  obtain ⟨x,xl,low⟩ := S.stalledRank two
  have xo : x ∉ S.unexposed := fun xu =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp xu).1).2 (Finset.mem_filter.mp xl).1
  have m6 := S.width
  apply S.pack (insert x S.unexposed) (B \ S.X)
    (Finset.insert_subset (S.la xl) S.unexposedA) Finset.sdiff_subset (2*m-3)
  · have count := S.unexposedCount
    have size := Finset.card_sdiff_add_card_eq_card S.xb
    rw [S.bSize] at size
    rw [Finset.card_insert_of_notMem xo]
    have le := S.anchorBound
    omega
  · intro y hy
    rcases Finset.mem_insert.mp hy with eq | yu
    · subst y; omega
    have le := S.unexposedLow F.zero (F.tTwo.trans (by decide)) y yu
    have pos := Finset.card_pos.mpr ⟨f,F.ft⟩
    omega
  · intro z hz
    obtain ⟨zb,zx⟩ := Finset.mem_sdiff.mp hz
    have le := S.bBound F.zero (el.trans two.ge) z zb zx
    omega
  · omega

theorem lOne : S.L.card ≤ 1 := by
  have le := S.lSize
  by_contra large
  exact F.doubleLight (by omega)

theorem width : S.X.card = S.L.card := by
  have xl := S.x_le_l
  have le := F.lOne
  by_contra neq
  obtain ⟨x,xl'⟩ := Finset.card_pos.mp (show 0 < S.L.card by omega)
  obtain ⟨z,zb,xz⟩ := S.cut.red x (Finset.mem_filter.mp xl').1
  have pos := Finset.card_pos.mpr ⟨z,S.light xl' zb xz⟩
  omega

theorem rOutside (x : Fin n) (xr : x ∈ F.R) : x ∉ S.unexposed := by
  intro xu
  obtain ⟨xp,xe⟩ := Finset.mem_sdiff.mp xu
  exact xe (F.rExposed xr (Finset.mem_sdiff.mp xp).2)

theorem rThin (z : Fin n) (zv : z ∈ F.V)
    (miss : ∀ x ∈ F.R, G.adj z x ≠ true) : Thin G F.pool z := by
  apply (F.vpool zv).restrict
  intro x h zx
  exact Finset.mem_sdiff.mpr ⟨h,fun xr => miss x xr zx⟩

theorem rSparse : edgeCount G F.pool + 1 ≤ F.pool.card := by
  let P : Nodes n := {p,q}
  let D := (P \ S.L) ∪ (S.E \ F.R)
  have sub : F.pool ⊆ A := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
  have width := S.width
  have pool := F.poolSize
  have le := F.lOne
  have lp : S.L ⊆ P := Finset.filter_subset _ _
  have size := Finset.card_sdiff_add_card_eq_card lp
  rw [show P.card = 2 by simp [P,S.ne]] at size
  have bound : D.card ≤ 2 := by
    have cap := Finset.card_union_le (P \ S.L) (S.E \ F.R)
    have pay := F.uncovered.trans ((Finset.card_le_card F.kx).trans S.x_le_l)
    unfold D
    omega
  apply sparsePool G F.pool B D (S.cut.apart.mono sub (Finset.Subset.refl _))
    (by omega) bound
  intro x hx xd
  obtain ⟨h,xr⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨xa,xl⟩ := Finset.mem_sdiff.mp h
  exact S.a_thin x xa
    (fun xp => xd (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨xp,xl⟩))))
    (fun xe => xd (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨xe,xr⟩))))

end Blue
#print axioms Solo.anchorBound
#print axioms Blue.doubleLight
#print axioms Blue.width
#print axioms Blue.rSparse
end Formal384b.Anchored
