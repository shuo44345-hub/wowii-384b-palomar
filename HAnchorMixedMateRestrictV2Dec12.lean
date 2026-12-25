module

public import HAnchorMixedMateIntruderV2Dec12
public import HAnchorMixedMatePoolDec12

@[expose] public section

/-! The paired B edge at width six forces the tight-anchor case.
    Among U minus x there is room for a single site of rank four
    whenever an ordinary leaf is present. -/

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem mateRestrict (small : m = 6) (zv : z ∈ D.V) (all : D.toSolo.X ⊆ D.toSolo.T) :
    u ∈ D.U ∧ ∃ b ∈ D.toSolo.X, b ∉ D.K := by
  have option (a) (au : a ∈ D.U) (ax : a ≠ x) : a = u ∨ D.Regular a := by
    by_cases h : a = u
    · exact Or.inl h
    exact Or.inr ⟨au,fun ia => D.mateNoIA small zv all ia,ax,h,
      D.mateActive small zv all au ax⟩
  have same {a b} (ra : D.Regular a) (bu : b ∈ D.U) (bx : b ≠ x) : a = b := by
    obtain ⟨eq,full,clear⟩ := D.mateRegular small zv all ra
    have le : G.trianglesAt b ≤ 4 := by
      rcases option b bu bx with e|rb
      · subst b; exact D.mateUpperU small zv bu full clear
      exact (D.mateRegular small zv all rb).1.le
    have low := D.mateFourA (D.Usub bu) bx
    exact D.C.unique (D.toSolo.aHigh (D.Usub ra.1)) (D.toSolo.aHigh (D.Usub bu)) (by omega)
  have one : (D.U.erase x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ax,au⟩ := Finset.mem_erase.mp ha
    obtain ⟨bx,bu⟩ := Finset.mem_erase.mp hb
    rcases option a au ax with e | ra
    · rcases option b bu bx with f | rb
      · exact e.trans f.symm
      · exact (same rb au ax).symm
    · exact same ra bu bx
  have mass := D.uMass
  have cap := D.eSize
  have size := D.sBound.trans D.toSolo.lightBound
  have xu : x ∈ D.U := by
    by_contra no
    rw [Finset.erase_eq_of_notMem no] at one
    omega
  have two : D.U.card = 2 := by
    rw [Finset.card_erase_of_mem xu] at one
    omega
  obtain ⟨b,bt⟩ := Finset.card_pos.mp
    (show 0 < (D.toSolo.T ∩ D.toSolo.X).card by omega)
  obtain ⟨tB,bX⟩ := Finset.mem_inter.mp bt
  have no : b ∉ D.K := fun h =>
    D.unexposed xu tB ((G.symm _ _).trans (Finset.mem_filter.mp h).2)
  refine ⟨?_,b,bX,no⟩
  have by6 : b ∈ D.Y6 := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨D.toSolo.xb bX,?_⟩,no⟩
    rw [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e)
    · exact D.yOut (e ▸ bX)
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp zv).1).2 (e ▸ bX)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < (D.U.erase x).card by rw [Finset.card_erase_of_mem xu,two]; decide)
  obtain ⟨ax,au⟩ := Finset.mem_erase.mp ha
  rcases option a au ax with h | reg
  · exact h ▸ au
  exact False.elim ((D.mateRegular small zv all reg).2.2 b by6 bX)

#print axioms mateRestrict

end Frame
end Formal384b.Anchored.Mixed
