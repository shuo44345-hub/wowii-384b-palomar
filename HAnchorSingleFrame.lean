module

public import HAnchorThinDec12
public import H11StrictCentersDec12

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}

structure Frame (m : Nat) (G : Graph n) (t p q a u b c : Fin n) (A B : Nodes n) : Prop
    extends Solo m G t p q A B where
  frag : flimsy G A B {p,q} = {a}
  stable : ∀ z ∈ B, degreeOn G A z = 2 → z ∈ anchors G {p,q} B
  mate : nbr G A a = {u}
  seen : nbr G B a = {b,c}
  sep : b ≠ c

theorem construct (S : Solo m G t p q A B)
    (one : (flimsy G A B {p,q}).card = 1)
    (zero : (flimsy G B A (anchors G {p,q} B)).card = 0) :
    ∃ a u b c, Frame m G t p q a u b c A B := by
  obtain ⟨a,fa⟩ := Finset.card_eq_one.mp one
  have ha : a ∈ flimsy G A B {p,q} := by rw [fa]; simp
  obtain ⟨within,across,_⟩ := S.rankA a ha
  obtain ⟨u,mu⟩ := Finset.card_eq_one.mp (show (nbr G A a).card = 1 from within)
  obtain ⟨b,c,ne,bc⟩ := Finset.card_eq_two.mp (show (nbr G B a).card = 2 from across)
  refine ⟨a,u,b,c,S,fa,?_,mu,bc,ne⟩
  intro z zb two
  by_contra outside
  have mem : z ∈ flimsy G B A (anchors G {p,q} B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨zb,outside⟩,two⟩
  rw [Finset.card_eq_zero.mp zero] at mem
  exact Finset.notMem_empty _ mem

namespace Frame
variable (D : Frame m G t p q a u b c A B)

def L (_ : Frame m G t p q a u b c A B) : Nodes n :=
  ({p,q} : Nodes n).filter (fun x => degreeOn G B x = 1)

noncomputable def X (_ : Frame m G t p q a u b c A B) : Nodes n :=
  anchors G {p,q} B

def T (_ : Frame m G t p q a u b c A B) : Nodes n :=
  B.filter (fun x => degreeOn G A x = 2)

def E : Nodes n := (A \ {p,q}).filter (fun x => ∃ z ∈ D.T, G.adj z x = true)

def Ctr (_ : Frame m G t p q a u b c A B) : Nodes n := {b,c}
noncomputable def Y : Nodes n := (B \ D.Ctr) \ D.X
def P : Nodes n := A.erase a \ D.L

def W : Nodes n := ((A \ {p,q}) \ D.E).filter (fun x =>
  x ≠ a ∧ x ≠ u ∧ degreeOn G A x = 1)

include D

theorem fa : a ∈ flimsy G A B {p,q} := by rw [D.frag]; simp
theorem aa : a ∈ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp D.fa).1).1
theorem afree : a ∉ ({p,q} : Nodes n) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp D.fa).1).2
theorem aRank : G.trianglesAt a ≤ 3 := (D.toSolo.rankA a D.fa).2.2.2
theorem aOne : degreeOn G A a = 1 := (D.toSolo.rankA a D.fa).1

theorem ua : u ∈ A ∧ G.adj a u = true :=
  Finset.mem_filter.mp (show u ∈ nbr G A a by rw [D.mate]; simp)

theorem onlyMate {x} (xa : x ∈ A) (ax : G.adj a x = true) : x = u := by
  have hit : x ∈ nbr G A a := Finset.mem_filter.mpr ⟨xa,ax⟩
  rwa [D.mate,Finset.mem_singleton] at hit

theorem centers (y) : y ∈ D.Ctr ↔ y ∈ B ∧ G.adj a y = true := by
  change y ∈ ({b,c} : Nodes n) ↔ _
  rw [← D.seen]
  exact Finset.mem_filter

theorem ctrSize : D.Ctr.card = 2 := by simp [Ctr,D.sep]
theorem ctrB : D.Ctr ⊆ B := fun y h => ((D.centers y).mp h).1

theorem xb : D.X ⊆ B := fun _ h => ((anchorIff _ _ _ _).mp h).1
theorem tx : D.T ⊆ D.X := by
  intro z h
  exact D.stable _ (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
theorem tb : D.T ⊆ B := D.tx.trans D.xb
theorem ea : D.E ⊆ A := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
theorem la : D.L ⊆ A := fun _ h => D.cut.left (Finset.mem_filter.mp h).1
theorem pa' : D.P ⊆ A := fun _ h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2
theorem yb : D.Y ⊆ B := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
theorem wa : D.W ⊆ A := fun _ h =>
  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1

theorem lSize : D.L.card ≤ 2 := (Finset.card_filter_le _ _).trans (by simp [D.ne])

theorem witness {z} (zX : z ∈ D.X) :
    ∃ x ∈ D.L, nbr G B x = {z} := by
  obtain ⟨_,x,xr,eq⟩ := (anchorIff _ _ _ _).mp zX
  have one : (nbr G B x).card = 1 := by rw [eq]; simp
  exact ⟨x,Finset.mem_filter.mpr ⟨xr,one⟩,eq⟩

theorem light {x} (xl : x ∈ D.L) {y} (yb : y ∈ B) (xy : G.adj x y = true) :
    y ∈ D.X := by
  obtain ⟨pin,one⟩ := Finset.mem_filter.mp xl
  have eq : nbr G B x = {y} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨yb,xy⟩))
      (show (nbr G B x).card ≤ ({y} : Nodes n).card by rw [Finset.card_singleton]; exact one.le)).symm
  exact (anchorIff G _ _ _).mpr ⟨yb,x,pin,eq⟩

theorem anchorPin {z} (zx : z ∈ D.X) : ∃ x ∈ ({p,q} : Nodes n), G.adj z x = true := by
  obtain ⟨x,xl,eq⟩ := D.witness zx
  have hit : z ∈ nbr G B x := by rw [eq]; simp
  exact ⟨x,(Finset.mem_filter.mp xl).1,(G.symm _ _).trans (Finset.mem_filter.mp hit).2⟩

#print axioms construct
#print axioms light
end Frame
end Formal384b.Anchored.SingleA
