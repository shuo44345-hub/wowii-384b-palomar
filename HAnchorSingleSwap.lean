module

public import HAnchorSingleFrame
public import HAnchorExchangeDec12

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

def Special : Nodes n := D.W.filter (fun x => ∃ y ∈ D.Ctr, G.adj y x = true)

include D

theorem leaf {x} (xw : x ∈ D.W) :
    x ∉ ({p,q} : Nodes n) ∧ x ∉ D.E ∧ x ≠ a ∧ x ≠ u ∧ degreeOn G A x = 1 := by
  obtain ⟨h,z⟩ := Finset.mem_filter.mp xw
  obtain ⟨i,e⟩ := Finset.mem_sdiff.mp h
  exact ⟨(Finset.mem_sdiff.mp i).2,e,z⟩

theorem noTight {x} (xa : x ∈ A) (free : x ∉ ({p,q} : Nodes n)) (clear : x ∉ D.E)
    {z} (zb : z ∈ B) (two : degreeOn G A z = 2) : G.adj z x ≠ true :=
  fun e => clear (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xa,free⟩,z,
    Finset.mem_filter.mpr ⟨zb,two⟩,e⟩)

theorem swapA (clear : a ∉ D.E) {x} (xw : x ∈ D.W)
    {y} (yc : y ∈ D.Ctr) (yx : G.adj y x = true) :
    ∃ z ∈ D.Ctr, z ≠ y ∧ G.adj z y ≠ true ∧ degreeOn G A z = 3 ∧ G.adj z x = true := by
  obtain ⟨xp,xe,xa,xu,one⟩ := D.leaf xw
  obtain ⟨yb,ay⟩ := (D.centers y).mp yc
  obtain ⟨z,zb,ne,no,h⟩ := D.toSolo.exchange a x y D.aa (D.wa xw) yb D.afree xp xa.symm
    (fun ax => xu (D.onlyMate (D.wa xw) ax)) D.aOne.ge one.ge
    ((G.symm _ _).trans ay) yx D.stable
  rcases h with ⟨two,za|zx⟩|⟨three,za,zx⟩
  · exact False.elim (D.noTight D.aa D.afree clear zb two za)
  · exact False.elim (D.noTight (D.wa xw) xp xe zb two zx)
  exact ⟨z,(D.centers z).mpr ⟨zb,(G.symm _ _).trans za⟩,ne,no,three,zx⟩

theorem allThree (clear : a ∉ D.E) {x} (xs : x ∈ D.Special) :
    (∀ y ∈ D.Ctr, degreeOn G A y = 3 ∧ G.adj y x = true) ∧
    (∀ y ∈ D.Ctr, ∀ z ∈ D.Ctr, G.adj y z ≠ true) := by
  obtain ⟨xw,y,yc,yx⟩ := Finset.mem_filter.mp xs
  obtain ⟨z,zc,zy,no,dz,zx⟩ := D.swapA clear xw yc yx
  have all : D.Ctr = {z,y} := by
    symm
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset zc (Finset.singleton_subset_iff.mpr yc))
      (by rw [D.ctrSize]; simp [zy])
  obtain ⟨w,wc,wz,_,dw,_⟩ := D.swapA clear xw zc zx
  rw [all] at wc
  have wy : w = y := (Finset.mem_singleton.mp ((Finset.mem_insert.mp wc).resolve_left wz))
  subst w
  rw [all]
  constructor
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨dz,zx⟩
    exact ⟨dw,yx⟩
  intro i hi j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · simp [G.loopless]
  · exact no
  · exact fun e => no ((G.symm _ _).trans e)
  · simp [G.loopless]

theorem commonU (clear : a ∉ D.E) {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) {w} (aw : G.adj a w = true) (yw : G.adj y w = true) :
    w = u := by
  have hi := D.toSolo.highOnly (D.toSolo.aHigh D.aa) D.afree w aw
  rw [← D.cut.cover] at hi
  rcases Finset.mem_union.mp hi with wa|wb
  · exact D.onlyMate wa aw
  exact False.elim ((D.allThree clear xs).2 _ yc _ ((D.centers _).mpr ⟨wb,aw⟩) yw)

theorem profile (clear : a ∉ D.E) {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) :
    nbr G A y = {a,u,x} := by
  obtain ⟨three,yx⟩ := (D.allThree clear xs).1 y yc
  have ay := ((D.centers _).mp yc).2
  obtain ⟨w,aw,yw⟩ := D.C.paid a y ay
  have eq := D.commonU clear xs yc aw yw
  subst w
  have xw := (Finset.mem_filter.mp xs).1
  obtain ⟨_,_,xa,xu,_⟩ := D.leaf xw
  have au := edgeNe G D.ua.2
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨D.aa,(G.symm _ _).trans ay⟩)
      (Finset.insert_subset (Finset.mem_filter.mpr ⟨D.ua.1,yw⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨D.wa xw,yx⟩)))
  change degreeOn G A y ≤ _
  rw [three]
  simp [au,xa.symm,xu.symm]

theorem fewSpecial (clear : a ∉ D.E) : D.Special.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have bc : b ∈ D.Ctr := by simp [Ctr]
  have adj := ((D.allThree clear hy).1 b bc).2
  have yw := (Finset.mem_filter.mp hy).1
  obtain ⟨_,_,ya,yu,_⟩ := D.leaf yw
  have mem : y ∈ nbr G A b := Finset.mem_filter.mpr ⟨D.wa yw,adj⟩
  rw [D.profile clear hx bc] at mem
  simpa [ya,yu,eq_comm] using mem

#print axioms swapA
#print axioms profile
#print axioms fewSpecial

end Frame
end Formal384b.Anchored.SingleA
