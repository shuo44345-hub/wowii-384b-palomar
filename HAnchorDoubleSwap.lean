module

public import HAnchorDoubleFrame

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

/-- Local obstruction for one of two distinct fragile sites, with no singleton or
    unexposed-site assumption; all B cross-degrees are at least three. -/
def Special : Nodes n := D.W.filter (fun x => ∃ y ∈ D.Ctr, G.adj y x = true)

include D

theorem leaf {x} (xw : x ∈ D.W) :
    x ∉ ({p,q} : Nodes n) ∧ x ∉ D.E ∧ x ≠ a ∧ x ≠ u ∧ degreeOn G A x = 1 := by
  obtain ⟨h,z⟩ := Finset.mem_filter.mp xw
  obtain ⟨i,e⟩ := Finset.mem_sdiff.mp h
  exact ⟨(Finset.mem_sdiff.mp i).2,e,z⟩

theorem swapA {x} (xw : x ∈ D.W)
    {y} (yc : y ∈ D.Ctr) (yx : G.adj y x = true) :
    ∃ z ∈ D.Ctr, z ≠ y ∧ G.adj z y ≠ true ∧ degreeOn G A z = 3 ∧ G.adj z x = true := by
  obtain ⟨xp,xe,xa,xu,one⟩ := D.leaf xw
  obtain ⟨yb,ay⟩ := (D.centers y).mp yc
  obtain ⟨z,zb,ne,no,h⟩ := D.toSolo.exchange a x y D.aa (D.wa xw) yb D.afree xp xa.symm
    (fun ax => xu (D.onlyMate (D.wa xw) ax)) D.aOne.ge one.ge
    ((G.symm _ _).trans ay) yx D.stable
  rcases h with ⟨two,za|zx⟩|⟨three,za,zx⟩
  · exact False.elim (D.noT (Finset.mem_filter.mpr ⟨zb,two⟩))
  · exact False.elim (D.noT (Finset.mem_filter.mpr ⟨zb,two⟩))
  exact ⟨z,(D.centers z).mpr ⟨zb,(G.symm _ _).trans za⟩,ne,no,three,zx⟩

theorem allThree {x} (xs : x ∈ D.Special) :
    (∀ y ∈ D.Ctr, degreeOn G A y = 3 ∧ G.adj y x = true) ∧
    (∀ y ∈ D.Ctr, ∀ z ∈ D.Ctr, G.adj y z ≠ true) := by
  obtain ⟨xw,y,yc,yx⟩ := Finset.mem_filter.mp xs
  obtain ⟨z,zc,zy,no,dz,zx⟩ := D.swapA xw yc yx
  have all : D.Ctr = {z,y} := by
    symm
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset zc (Finset.singleton_subset_iff.mpr yc))
      (by rw [D.ctrSize]; simp [zy])
  obtain ⟨w,wc,wz,_,dw,_⟩ := D.swapA xw zc zx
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

theorem commonU {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) {w} (aw : G.adj a w = true) (yw : G.adj y w = true) :
    w = u := by
  have hi := D.toSolo.highOnly (D.toSolo.aHigh D.aa) D.afree w aw
  rw [← D.cut.cover] at hi
  rcases Finset.mem_union.mp hi with wa|wb
  · exact D.onlyMate wa aw
  exact False.elim ((D.allThree xs).2 _ yc _ ((D.centers _).mpr ⟨wb,aw⟩) yw)

theorem profile {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) :
    nbr G A y = {a,u,x} := by
  obtain ⟨three,yx⟩ := (D.allThree xs).1 y yc
  have ay := ((D.centers _).mp yc).2
  obtain ⟨w,aw,yw⟩ := D.C.paid a y ay
  have eq := D.commonU xs yc aw yw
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

theorem fewSpecial : D.Special.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have bc : b ∈ D.Ctr := by simp [Ctr]
  have adj := ((D.allThree hy).1 b bc).2
  have yw := (Finset.mem_filter.mp hy).1
  obtain ⟨_,_,ya,yu,_⟩ := D.leaf yw
  have mem : y ∈ nbr G A b := Finset.mem_filter.mpr ⟨D.wa yw,adj⟩
  rw [D.profile hx bc] at mem
  simpa [ya,yu,eq_comm] using mem

theorem notAnchor {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) : y ∉ D.X := by
  intro yX
  obtain ⟨r,rl,eq⟩ := D.witness yX
  have pin := (Finset.mem_filter.mp rl).1
  have hit : y ∈ nbr G B r := by rw [eq]; simp
  have yr := (G.symm _ _).trans (Finset.mem_filter.mp hit).2
  have mem : r ∈ nbr G A y := Finset.mem_filter.mpr ⟨D.la rl,yr⟩
  rw [D.profile xs yc] at mem
  have xa := (D.leaf (Finset.mem_filter.mp xs).1).1
  have eqr : r = u := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    exact (mem.resolve_left (fun e => D.afree (e ▸ pin))).resolve_right (fun e => xa (e ▸ pin))
  have alt : (D.Ctr.erase y).card = 1 := by rw [Finset.card_erase_of_mem yc,D.ctrSize]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (D.Ctr.erase y).card by omega)
  obtain ⟨ne,zc⟩ := Finset.mem_erase.mp hz
  have rz : r ∈ nbr G A z := by rw [D.profile xs zc,eqr]; simp
  have zr : z ∈ nbr G B r := Finset.mem_filter.mpr
    ⟨D.ctrB zc,(G.symm _ _).trans (Finset.mem_filter.mp rz).2⟩
  rw [eq,Finset.mem_singleton] at zr
  exact ne zr

/-- The center has at most five neighbors. Its neighbor a sees
    only u among them, so deleting a leaves at most six link edges. -/
theorem specialRank {x} (xs : x ∈ D.Special)
    {y} (yc : y ∈ D.Ctr) : G.trianglesAt y ≤ 7 := by
  have h := D.toSolo.strictB y (D.ctrB yc) (D.notAnchor xs yc)
  have cross := ((D.allThree xs).1 _ yc).1
  have total := D.toSolo.total (D.toSolo.bHigh (D.ctrB yc)) (D.toSolo.bOff (D.ctrB yc))
  let N := nbr G Finset.univ y
  have an : a ∈ N := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(G.symm _ _).trans ((D.centers y).mp yc).2⟩
  have deg : N.card ≤ 5 := by
    change degreeOn G Finset.univ y ≤ 5
    rw [degreeAll]
    omega
  have rest := edgeBound G (N.erase a)
  rw [Finset.card_erase_of_mem an] at rest
  have cap := Nat.mul_le_mul (show N.card-1 ≤ 4 by omega) (show N.card-1-1 ≤ 3 by omega)
  have uniq : nbr G N a ⊆ ({u} : Nodes n) := by
    intro w hw
    obtain ⟨wn,aw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_singleton.mpr (D.commonU xs yc aw (Finset.mem_filter.mp wn).2)
  have one : degreeOn G N a ≤ 1 :=
    (Finset.card_le_card uniq).trans (Finset.card_singleton u).le
  rw [trueRank]
  change edgeCount G N ≤ 7
  rw [edgeErase G an]
  omega

theorem sparseCtr {z} (zc : z ∈ D.Ctr)
    {V : Nodes n} (sub : V ⊆ D.W) : degreeOn G V z ≤ 1 := by
  have incl : nbr G V z ⊆ D.Special := by
    intro x hx
    obtain ⟨xv,zx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨sub xv,z,zc,zx⟩
  exact (Finset.card_le_card incl).trans (D.fewSpecial)


theorem intruderRank (intr : D.Special.Nonempty) : G.trianglesAt a = 2 := by
  obtain ⟨x,hx⟩ := intr
  have lo := D.C.floor a (D.toSolo.aHigh D.aa)
  by_contra high
  have full := fullLink G Finset.univ a (Finset.mem_univ _) (fun _ _ _ _ _ => Finset.mem_univ _)
    (by rw [degreeAll,(D.toSolo.rankA a D.fa).2.2.1]; omega)
  have bc : b ∈ D.Ctr := by simp [Ctr]
  have cc : c ∈ D.Ctr := by simp [Ctr]
  have adj := full b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,((D.centers _).mp bc).2⟩)
    c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,((D.centers _).mp cc).2⟩) D.sep
  exact (D.allThree hx).2 b bc c cc adj

theorem covers {x} (xw : x ∈ D.W) (out : x ∉ D.Special) :
    Thin G (B \ D.Ctr) x := by
  apply (D.thin (D.wa xw) (D.leaf xw).1).restrict
  intro y yb xy
  exact Finset.mem_sdiff.mpr ⟨yb,fun yc =>
    out (Finset.mem_filter.mpr ⟨xw,y,yc,(G.symm _ _).trans xy⟩)⟩

variable (K : Frame m G t p q d v e f A B)
include K

theorem loneIntruder (ne : a ≠ d) (one : D.Special.Nonempty) : ¬ K.Special.Nonempty := by
  intro two
  exact ne (D.C.unique (D.toSolo.aHigh D.aa) (K.toSolo.aHigh K.aa)
    ((D.intruderRank one).trans (K.intruderRank two).symm))

theorem separated (ne : a ≠ d) : Disjoint D.Ctr K.Ctr := by
  apply Finset.disjoint_left.mpr
  intro y yd yk
  exact D.loneIntruder K ne
    ⟨d,Finset.mem_filter.mpr ⟨D.otherLeaf K ne,y,yd,(G.symm _ _).trans ((K.centers y).mp yk).2⟩⟩
    ⟨a,Finset.mem_filter.mpr ⟨K.otherLeaf D ne.symm,y,yk,(G.symm _ _).trans ((D.centers y).mp yd).2⟩⟩

#print axioms specialRank
#print axioms intruderRank
#print axioms separated

end Frame
end Formal384b.Anchored.DoubleA
