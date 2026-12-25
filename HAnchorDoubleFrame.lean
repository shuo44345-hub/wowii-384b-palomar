module

public import HAnchorSharedDec12
public import HAnchorLightDec12
public import H11StrictSameDec12
public import H11StrictCentersDec12

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}

structure Frame (m : Nat) (G : Graph n) (t p q a u b c : Fin n) (A B : Nodes n) : Prop
    extends Solo m G t p q A B where
  fa : a ∈ flimsy G A B {p,q}
  pairSize : (flimsy G A B {p,q}).card = 2
  stable : ∀ z ∈ B, degreeOn G A z = 2 → z ∈ anchors G {p,q} B
  mate : nbr G A a = {u}
  seen : nbr G B a = {b,c}
  sep : b ≠ c

theorem construct (S : Solo m G t p q A B)
    (pairSize : (flimsy G A B {p,q}).card = 2)
    (a) (ha : a ∈ flimsy G A B {p,q}) :
    ∃ u b c, Frame m G t p q a u b c A B := by
  have zero := S.few
  obtain ⟨within,across,_⟩ := S.rankA a ha
  obtain ⟨u,mu⟩ := Finset.card_eq_one.mp (show (nbr G A a).card = 1 from within)
  obtain ⟨b,c,ne,bc⟩ := Finset.card_eq_two.mp (show (nbr G B a).card = 2 from across)
  refine ⟨u,b,c,S,ha,pairSize,?_,mu,bc,ne⟩
  intro z zb two
  by_contra outside
  have mem : z ∈ flimsy G B A (anchors G {p,q} B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨zb,outside⟩,two⟩
  rw [Finset.card_eq_zero.mp (show (flimsy G B A (anchors G {p,q} B)).card = 0 by omega)] at mem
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

def W : Nodes n := ((A \ {p,q}) \ D.E).filter (fun x =>
  x ≠ a ∧ x ≠ u ∧ degreeOn G A x = 1)

include D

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
theorem wa : D.W ⊆ A := fun _ h =>
  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1


theorem witness {z} (zx : z ∈ D.X) : ∃ x ∈ D.L, nbr G B x = {z} :=
  D.toSolo.witness zx

theorem xCap : D.X.card ≤ 1 := by
  by_cases h : D.L.card = 2
  · exact D.toSolo.singleAnchor h
  have l : D.L.card ≤ 2 := D.toSolo.lSize
  have k : D.X.card ≤ D.L.card := D.toSolo.x_le_l
  omega

theorem fourth {x} (h : x ∈ actualHigh G) (out : x ∉ flimsy G A B {p,q}) :
    4 ≤ G.trianglesAt x := by
  by_contra small
  have fs : flimsy G A B {p,q} ⊆ A :=
    fun _ z => (Finset.mem_sdiff.mp (Finset.mem_filter.mp z).1).1
  have cap := D.toSolo.cap _ 2 (Finset.insert_subset h (fs.trans D.toSolo.aHigh)) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with e | inF
    · subst z; omega
    exact (D.toSolo.rankA z inF).2.2.2)
  rw [Finset.card_insert_of_notMem out,D.pairSize] at cap
  omega

theorem rootRank {x} (xr : x ∈ ({p,q} : Nodes n)) : 4 ≤ G.trianglesAt x :=
  D.fourth (D.toSolo.aHigh (D.cut.left xr))
    (fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 xr)

theorem noT {z} (zt : z ∈ D.T) : False := by
  obtain ⟨x,xl,eq⟩ := D.witness (D.tx zt)
  have h : z ∈ nbr G B x := by rw [eq]; simp
  have xp := (Finset.mem_filter.mp xl).1
  have le := D.toSolo.lightCost x xl z (D.tb zt) (Finset.mem_filter.mp h).2
  rw [show degreeOn G A z = 2 from (Finset.mem_filter.mp zt).2] at le
  have ep := D.toSolo.rootPool x xp
  have one : D.toSolo.E.card ≤ 1 := (D.toSolo.e_le_t D.tx).trans
    ((Finset.card_le_card D.tx).trans D.xCap)
  have prod := Nat.mul_le_mul (show D.toSolo.E.card + 1 ≤ 2 by omega) one
  have lo := D.rootRank xp
  omega

theorem clear {x} : x ∉ D.E := by
  intro h
  obtain ⟨z,zt,_⟩ := (Finset.mem_filter.mp h).2
  exact D.noT zt

theorem thin {x} (xa : x ∈ A) (xr : x ∉ ({p,q} : Nodes n)) : Thin G B x :=
  D.toSolo.a_thin x xa xr D.clear

theorem toW {x} (xa : x ∈ A) (xr : x ∉ ({p,q} : Nodes n))
    (ne : x ≠ a) (un : x ≠ u) (act : 1 ≤ degreeOn G A x) : x ∈ D.W :=
  Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨xa,xr⟩,D.clear⟩,
    ne,un,le_antisymm ((D.thin xa xr).internal D.cut.apart) act⟩

theorem compareRank {x} (xa : x ∈ A) (ax : G.adj a x = true) :
    G.trianglesAt a ≤ G.trianglesAt x := by
  have lo := D.C.floor x (D.toSolo.aHigh xa)
  by_cases small : G.trianglesAt a ≤ 2
  · exact small.trans lo
  apply fullLower G a x ax
  rw [(D.toSolo.rankA a D.fa).2.2.1]
  omega

variable (K : Frame m G t p q d v e f A B)
include K

theorem apart : G.adj a d ≠ true := by
  intro h
  have l := D.compareRank K.aa h
  have r := K.compareRank D.aa ((G.symm _ _).trans h)
  exact edgeNe G h (D.C.unique (D.toSolo.aHigh D.aa) (K.toSolo.aHigh K.aa) (le_antisymm l r))

theorem roster (ne : a ≠ d) : flimsy G A B {p,q} = {a,d} := by
  symm
  exact Finset.eq_of_subset_of_card_le
    (Finset.insert_subset D.fa (Finset.singleton_subset_iff.mpr K.fa))
    (by rw [D.pairSize]; simp [ne])

theorem otherLeaf (ne : a ≠ d) : d ∈ D.W :=
  D.toW K.aa K.afree ne.symm (fun e => D.apart K (e.symm ▸ D.ua.2)) K.aOne.ge

#print axioms construct
#print axioms noT
#print axioms apart

end Frame
end Formal384b.Anchored.DoubleA
