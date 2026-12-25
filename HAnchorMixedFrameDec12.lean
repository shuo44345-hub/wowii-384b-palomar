module

public import HAnchorReverseDec12
public import HAnchorSharedDec12
public import H11StrictSameDec12
public import HAnchorSinglePools

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}

structure Frame (m : Nat) (G : Graph n) (t p q x u y z : Fin n) (A B : Nodes n) : Prop
    extends Solo m G t p q A B where
  fa : flimsy G A B {p,q} = {x}
  fb : flimsy G B A (anchors G {p,q} B) = {y}
  ax : nbr G A x = {u}
  by' : nbr G B y = {z}

theorem construct (S : Solo m G t p q A B)
    (one : (flimsy G A B {p,q}).card = 1)
    (other : (flimsy G B A (anchors G {p,q} B)).card = 1) :
    ∃ x u y z, Frame m G t p q x u y z A B := by
  obtain ⟨x,fx⟩ := Finset.card_eq_one.mp one
  obtain ⟨y,fy⟩ := Finset.card_eq_one.mp other
  have dx := (S.rankA x (by rw [fx]; simp)).1
  have dy := (S.rankB y (by rw [fy]; simp)).1
  obtain ⟨u,ux⟩ := Finset.card_eq_one.mp (show (nbr G A x).card = 1 from dx)
  obtain ⟨z,zy⟩ := Finset.card_eq_one.mp (show (nbr G B y).card = 1 from dy)
  exact ⟨x,u,y,z,S,fx,fy,ux,zy⟩

namespace Frame
variable (D : Frame m G t p q x u y z A B)

def K (_ : Frame m G t p q x u y z A B) : Nodes n := nbr G B x
def R (_ : Frame m G t p q x u y z A B) : Nodes n := nbr G A y
def U : Nodes n := (A \ {p,q}) \ D.toSolo.E
noncomputable def V : Nodes n := (B \ D.toSolo.X) \ D.K
def IA : Nodes n := D.U.filter (fun a =>
  a ≠ x ∧ a ≠ u ∧ 1 ≤ degreeOn G A a ∧ ∃ b ∈ D.K, G.adj b a = true)
noncomputable def IB : Nodes n := D.V.filter (fun b =>
  b ≠ y ∧ b ≠ z ∧ 1 ≤ degreeOn G B b ∧ ∃ a ∈ D.R, G.adj a b = true)
noncomputable def M : Nat :=
  2*m - 5 + (D.K ∩ D.toSolo.X).card + D.IA.card + D.IB.card

include D

theorem xFrag : x ∈ flimsy G A B {p,q} := by rw [D.fa]; simp
theorem yFrag : y ∈ flimsy G B A (anchors G {p,q} B) := by rw [D.fb]; simp
theorem xA : x ∈ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp D.xFrag).1).1
theorem yB : y ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp D.yFrag).1).1
theorem xOut : x ∉ ({p,q} : Nodes n) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp D.xFrag).1).2
theorem yOut : y ∉ D.toSolo.X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp D.yFrag).1).2
theorem uA : u ∈ A := (Finset.mem_filter.mp (show u ∈ nbr G A x by rw [D.ax]; simp)).1
theorem zB : z ∈ B := (Finset.mem_filter.mp (show z ∈ nbr G B y by rw [D.by']; simp)).1
theorem xu : G.adj x u = true := (Finset.mem_filter.mp (show u ∈ nbr G A x by rw [D.ax]; simp)).2
theorem yz : G.adj y z = true := (Finset.mem_filter.mp (show z ∈ nbr G B y by rw [D.by']; simp)).2
theorem kSize : D.K.card = 2 := (D.toSolo.rankA x D.xFrag).2.1
theorem rSize : D.R.card = 2 := (D.toSolo.rankB y D.yFrag).2.1
theorem kB : D.K ⊆ B := Finset.filter_subset _ _
theorem rA : D.R ⊆ A := Finset.filter_subset _ _
theorem xOne : degreeOn G A x = 1 := (D.toSolo.rankA x D.xFrag).1
theorem yOne : degreeOn G B y = 1 := (D.toSolo.rankB y D.yFrag).1
theorem xLo : G.trianglesAt x ≤ 3 := (D.toSolo.rankA x D.xFrag).2.2.2
theorem yLo : G.trianglesAt y ≤ 3 := (D.toSolo.rankB y D.yFrag).2.2.2
theorem Usub : D.U ⊆ A := Finset.sdiff_subset.trans Finset.sdiff_subset
theorem Vsub : D.V ⊆ B := Finset.sdiff_subset.trans Finset.sdiff_subset

theorem miss : G.adj x y ≠ true := by
  intro h
  have xh := D.toSolo.aHigh D.xA
  have yh := D.toSolo.bHigh D.yB
  have low : G.trianglesAt x ≤ G.trianglesAt y := by
    by_cases small : G.trianglesAt x ≤ 2
    · exact small.trans (D.C.floor _ yh)
    apply fullLower G x y h
    rw [(D.toSolo.rankA x D.xFrag).2.2.1]
    omega
  have high : G.trianglesAt y ≤ G.trianglesAt x := by
    by_cases small : G.trianglesAt y ≤ 2
    · exact small.trans (D.C.floor _ xh)
    apply fullLower G y x ((G.symm _ _).trans h)
    rw [(D.toSolo.rankB y D.yFrag).2.2.1]
    omega
  exact edgeNe G h (D.C.unique xh yh (le_antisymm low high))

theorem unexposed {a} (ha : a ∈ D.U) {b} (hb : b ∈ D.toSolo.T) :
    G.adj b a ≠ true :=
  fun e => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp ha).1,b,hb,e⟩)

theorem uThin {a} (ha : a ∈ D.U) : Thin G B a :=
  D.toSolo.a_thin a (D.Usub ha) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).2
    (Finset.mem_sdiff.mp ha).2

theorem vThin {b} (hb : b ∈ D.V) : Thin G A b := by
  apply D.toSolo.thinB b (D.Vsub hb) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
  intro a af
  rw [D.fa,Finset.mem_singleton] at af
  subst a
  exact fun e => (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨D.Vsub hb,e⟩)

theorem yT : y ∈ D.toSolo.T := Finset.mem_filter.mpr ⟨D.yB,D.rSize⟩

theorem tCase {b} (hb : b ∈ D.toSolo.T) : b = y ∨ b ∈ D.toSolo.X := by
  by_cases h : b ∈ D.toSolo.X
  · exact .inr h
  have f : b ∈ flimsy G B A (anchors G {p,q} B) := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨D.toSolo.tb hb,h⟩,(Finset.mem_filter.mp hb).2⟩
  rw [D.fb,Finset.mem_singleton] at f
  exact .inl f

#print axioms miss
#print axioms vThin
end Frame
end Formal384b.Anchored.Mixed
