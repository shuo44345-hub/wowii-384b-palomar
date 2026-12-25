module

public import HAnchorMixedFrameDec12
public import HAnchorExactDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

noncomputable def P : Nodes n := A.erase x \ D.toSolo.L
noncomputable def H : Nodes n := (({p,q} : Nodes n) \ D.toSolo.L) ∪ D.toSolo.E
noncomputable def J : Nodes n := (B \ D.toSolo.T)

include D

theorem eSmall : (D.toSolo.E \ D.R).card ≤ (D.toSolo.T ∩ D.toSolo.X).card := by
  apply cardByRelation _ _ (fun a b => G.adj b a = true)
  · intro a h
    obtain ⟨ae,ar⟩ := Finset.mem_sdiff.mp h
    obtain ⟨_,b,bt,ba⟩ := Finset.mem_filter.mp ae
    have bx := (D.tCase bt).resolve_left (by
      intro e
      subst b
      exact ar (Finset.mem_filter.mpr ⟨D.toSolo.ea ae,ba⟩))
    exact ⟨b,Finset.mem_inter.mpr ⟨bt,bx⟩,ba⟩
  intro a h c k b l ba bc
  have ha := D.toSolo.ep (Finset.mem_sdiff.mp h).1
  have hc := D.toSolo.ep (Finset.mem_sdiff.mp k).1
  obtain ⟨bt,bx⟩ := Finset.mem_inter.mp l
  by_contra ne
  exact D.toSolo.anchorMiss _ _ b (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hc).2
    (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hc).1 ne bx (Finset.mem_filter.mp bt).2 ba bc

theorem eSize : D.toSolo.E.card ≤ 2 + (D.toSolo.T ∩ D.toSolo.X).card := by
  have pay := Finset.card_sdiff_add_card_inter D.toSolo.E D.R
  have le := D.eSmall
  have cost := (Finset.card_le_card (show D.toSolo.E ∩ D.R ⊆ D.R from
    Finset.inter_subset_right)).trans D.rSize.le
  omega

theorem sBound : (D.toSolo.T ∩ D.toSolo.X).card ≤ D.toSolo.L.card :=
  (Finset.card_le_card Finset.inter_subset_right).trans D.toSolo.x_le_l

theorem pA : D.P ⊆ A := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
theorem jB : D.J ⊆ B := Finset.sdiff_subset

theorem pSize : D.P.card + D.toSolo.L.card = m := by
  have sub : D.toSolo.L ⊆ A.erase x := by
    intro a al
    exact Finset.mem_erase.mpr ⟨fun e => D.xOut (e ▸ (Finset.mem_filter.mp al).1),D.toSolo.la al⟩
  unfold P
  rw [Finset.card_sdiff_add_card_eq_card sub,Finset.card_erase_of_mem D.xA,D.toSolo.aSize]
  omega

theorem jSize : D.J.card + 1 + (D.toSolo.T ∩ D.toSolo.X).card = m := by
  have eq : D.toSolo.T = insert y (D.toSolo.T ∩ D.toSolo.X) := by
    ext a
    constructor
    · intro at'
      exact Finset.mem_insert.mpr ((D.tCase at').imp_right fun h => Finset.mem_inter.mpr ⟨at',h⟩)
    intro h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact D.yT
    · exact (Finset.mem_inter.mp h).1
  have card := Finset.card_sdiff_add_card_eq_card D.toSolo.tb
  rw [D.toSolo.bSize] at card
  have small : D.toSolo.T.card = (D.toSolo.T ∩ D.toSolo.X).card + 1 :=
    (congrArg Finset.card eq).trans (Finset.card_insert_of_notMem
      (fun h => D.yOut (Finset.mem_inter.mp h).2))
  unfold J
  omega

theorem rootSize : (({p,q} : Nodes n) \ D.toSolo.L).card + D.toSolo.L.card = 2 := by
  rw [Finset.card_sdiff_add_card_eq_card (show D.toSolo.L ⊆ ({p,q} : Nodes n)
    from Finset.filter_subset _ _)]
  simp [D.ne]

theorem hSize : D.H.card + D.toSolo.L.card ≤ 4 + (D.toSolo.T ∩ D.toSolo.X).card := by
  have pay := Finset.card_union_le (({p,q} : Nodes n) \ D.toSolo.L) D.toSolo.E
  have size := D.rootSize
  have lim := D.eSize
  unfold H
  omega

theorem four : D.H.card ≤ 4 := by
  have h := D.hSize
  have s := D.sBound
  omega

theorem noCenter {a} (ap : a ∈ D.P) (ah : a ∉ D.H) : a ∈ D.U := by
  have r : a ∉ ({p,q} : Nodes n) := fun n => ah (Finset.mem_union.mpr
    (Or.inl (Finset.mem_sdiff.mpr ⟨n,(Finset.mem_sdiff.mp ap).2⟩)))
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨D.pA ap,r⟩,
    fun h => ah (Finset.mem_union.mpr (Or.inr h))⟩

theorem nThin {N : Nodes n} (np : N ⊆ D.P) (a : Fin n) (an' : a ∈ N) (ah : a ∉ D.H) :
    degreeOn G N a ≤ 1 :=
  (D.uThin (D.noCenter (np an') ah)).internal (D.cut.apart.mono_left (np.trans D.pA))

theorem pBudget : edgeCount G D.P ≤ m - D.toSolo.L.card + 2 := by
  have s := D.pSize
  have l := D.toSolo.lightBound
  have m6 := D.width
  have h := SingleA.Frame.smallPool G D.P D.H 4 (by omega) D.four
    (D.nThin (Finset.Subset.refl _))
  omega

theorem jBudget : edgeCount G D.J ≤ m - 1 := by
  have s := D.jSize
  have l := D.toSolo.lightBound
  have k := D.sBound
  have m6 := D.width
  have max := Finset.card_union_le D.K D.toSolo.X
  have ll := D.toSolo.x_le_l
  have kk := D.kSize
  have h := SingleA.Frame.smallPool G D.J (D.K ∪ D.toSolo.X) 3 (by omega) (by omega) (by
    intro b bj bo
    obtain ⟨bk,bx⟩ := not_or.mp (fun h => bo (Finset.mem_union.mpr h))
    have bv : b ∈ D.V := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨D.jB bj,bx⟩,bk⟩
    exact (D.vThin bv).internal (D.cut.apart.symm.mono_left D.jB))
  omega

theorem vThinP {b} (bv : b ∈ D.V) : Thin G D.P b := by
  apply (D.vThin bv).restrict
  intro a aa ba
  have ab := (G.symm _ _).trans ba
  obtain ⟨h,o⟩ := Finset.mem_sdiff.mp bv
  obtain ⟨bb,bx⟩ := Finset.mem_sdiff.mp h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
    ⟨fun e => o (Finset.mem_filter.mpr ⟨bb,e ▸ ab⟩),aa⟩,fun l => bx (D.toSolo.light l bb ab)⟩

theorem uThinJ {a} (au : a ∈ D.U) : Thin G D.J a :=
  D.toSolo.a_pool a (D.Usub au) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp au).1).2
    (Finset.mem_sdiff.mp au).2

#print axioms eSize
#print axioms pBudget
#print axioms jBudget
end Frame
end Formal384b.Anchored.Mixed
