module

public import HAnchorMixedMateBaseDec12

@[expose] public section

/-! Once all anchors are tight, no unexposed A isolate remains.
    A regular unexposed leaf must have rank four and use both spare
    vertices of B. This also forces an improvement at u. -/

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem matePoolSize (small : m = 6) : (B \ {y,z}).card = 4 := by
  have sub : ({y,z} : Nodes n) ⊆ B :=
    Finset.insert_subset D.yB (Finset.singleton_subset_iff.mpr D.zB)
  rw [Finset.card_sdiff_of_subset sub,D.toSolo.bSize,small]
  simp [edgeNe G D.yz]

theorem mateCenters (zv : z ∈ D.V) (clear : ∀ b ∈ D.Y6, b ∉ D.toSolo.X) :
    Centers G A (B \ {y,z}) D.K :=
  ⟨D.cut.apart.symm.mono_left Finset.sdiff_subset,D.mateKO zv,D.kSize,
    fun b h => D.vThin (D.mateYV h (clear b h))⟩

theorem mateActive (small : m = 6) (zv : z ∈ D.V)
    (all : D.toSolo.X ⊆ D.toSolo.T) {a} (au : a ∈ D.U) (ax : a ≠ x) :
    1 ≤ degreeOn G A a := by
  by_contra iso
  let N := nbr G Finset.univ a
  have na (i : Fin n) (ia : i ∈ A) (ai : G.adj a i = true) :=
    iso (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨ia,ai⟩⟩)
  have sub : N ⊆ B \ {y,z} := by
    intro i hi
    have ai := (Finset.mem_filter.mp hi).2
    have full := D.toSolo.highOnly (D.toSolo.aHigh (D.Usub au))
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp au).1).2 i ai
    rw [←D.cut.cover] at full
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp full).resolve_left (fun ia => na i ia ai),?_⟩
    rw [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e)
    · subst i; exact D.unexposed au D.yT ((G.symm _ _).trans ai)
    · subst i
      obtain ⟨w,wa,_,aw⟩ := D.mateZA zv au ((G.symm _ _).trans ai)
      exact na w wa aw
  have size : 4 ≤ N.card := by
    change 4 ≤ degreeOn G Finset.univ a
    rw [degreeAll]
    exact D.mateDegree (D.Usub au) ax
  have four := D.matePoolSize small
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have clear (b) (h : b ∈ D.Y6) (bx : b ∈ D.toSolo.X) : False := by
    have bn : b ∈ N := by rw [eq]; exact (Finset.mem_sdiff.mp h).1
    exact D.unexposed au (all bx) ((G.symm _ _).trans (Finset.mem_filter.mp bn).2)
  have max := (D.mateCenters zv clear).budget
  have min := D.mateFourA (D.Usub au) ax
  rw [trueRank] at min
  change 4 ≤ edgeCount G N at min
  rw [eq] at min
  omega

theorem mateRegular (small : m = 6) (zv : z ∈ D.V)
    (all : D.toSolo.X ⊆ D.toSolo.T) {a} (reg : D.Regular a) :
    G.trianglesAt a = 4 ∧ edgeCount G D.Y6 = 1 ∧
      ∀ b ∈ D.Y6, b ∉ D.toSolo.X := by
  let N := insert z D.Y6
  have miss (b) (h : b ∈ D.Y6) : b ∉ ({y,z} : Nodes n) :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
  have off : z ∉ D.Y6 := fun h => miss z h (by simp)
  have thin : Thin G N a := by
    apply (D.uThin reg.1).restrict
    intro b bb ab
    obtain ⟨bv,by'⟩ := D.contact all reg bb ((G.symm _ _).trans ab)
    by_cases bz : b = z
    · exact Finset.mem_insert.mpr (Or.inl bz)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨bb,by simp [by',bz]⟩,(Finset.mem_sdiff.mp bv).2⟩))
  have size : N.card = 3 := by
    unfold N
    rw [Finset.card_insert_of_notMem off,D.mateYSize small zv]
  have idle : degreeOn G D.Y6 z = 0 := by
    by_contra nz
    obtain ⟨b,hb⟩ := Finset.card_pos.mp
      (show 0 < (nbr G D.Y6 z).card from Nat.pos_of_ne_zero nz)
    obtain ⟨by6,zb⟩ := Finset.mem_filter.mp hb
    exact miss b by6 (Finset.mem_insert.mpr (Or.inl (D.mateZOnly zv (D.mateYB by6) zb)))
  have eq : edgeCount G N = edgeCount G D.Y6 := by
    unfold N
    rw [edgeInsert G _ _ off,idle,Nat.add_zero]
  have low := thin.bound
  have high := D.mateFourA (D.Usub reg.1) reg.2.2.1
  have cap := edgeBound G D.Y6
  rw [D.mateYSize small zv] at cap
  have full := thin.tight (by omega) (by omega)
  obtain ⟨i,hi⟩ := full
  refine ⟨by omega,by omega,?_⟩
  intro b h bx
  have ab := hi.seen b (Finset.mem_insert.mpr (Or.inr h))
  exact D.unexposed reg.1 (all bx) ((G.symm _ _).trans ab)

theorem mateUpperU (small : m = 6) (zv : z ∈ D.V) (uu : u ∈ D.U)
    (full : edgeCount G D.Y6 = 1) (clear : ∀ b ∈ D.Y6, b ∉ D.toSolo.X) :
    G.trianglesAt u ≤ 4 := by
  have C := D.mateCenters zv clear
  have budget := C.budget
  have size := D.matePoolSize small
  have cap : edgeCount G (B \ {y,z}) ≤ 2 := by
    by_contra big
    have low : edgeCount G D.Y6 = 0 := (C.atLimit (by omega)).1
    omega
  have sub : nbr G B u ⊆ B \ {y,z} := by
    intro b h
    obtain ⟨bb,ub⟩ := Finset.mem_filter.mp h
    refine Finset.mem_sdiff.mpr ⟨bb,?_⟩
    rw [Finset.mem_insert,Finset.mem_singleton]
    rintro (e|e)
    · subst b; exact D.unexposed uu D.yT ((G.symm _ _).trans ub)
    · subst b; exact D.mateNoZU zv uu ((G.symm _ _).trans ub)
  have pay := (edgeMono G sub).trans cap
  have d := degreeMono G (show nbr G B u ⊆ B from Finset.filter_subset _ _) x
  have two : degreeOn G B x = 2 := D.kSize
  rw [(D.uThin uu).split (D.cut.toRule.out D.xA) ((G.symm _ _).trans D.xu)]
  omega

#print axioms mateActive
#print axioms mateRegular
#print axioms mateUpperU

end Frame
end Formal384b.Anchored.Mixed
