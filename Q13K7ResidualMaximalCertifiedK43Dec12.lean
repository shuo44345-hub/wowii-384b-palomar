module

public import Std
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Positive sums use Nat, so taking larger contact masks cannot overflow.
A row is the real adjacency of the seven sites. For each fixed row, failure
of the three legal keeper templates separates into one condition on C and
one on D. The binary finite certificates therefore need only the maxima. -/
namespace Formal384b.K7MaxCertificate
abbrev M := Fin 128
def sites : List Nat := [0,1,2,3,4,5,6]
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
def triples : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
def bit (x : M) (i : Nat) := x.val.testBit i
def edge (A : List M) (i j : Nat) := bit (A[i]?.getD 0) j
def one (b : Bool) : Nat := if b then 1 else 0
def count {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a::l => one (p a) + count p l
def sub (x y : M) : Bool := sites.all fun i => !(bit x i) || bit y i

theorem one_le {p q : Bool} (h : p=true → q=true) : one p ≤ one q := by
  cases p <;> cases q <;> simp_all [one]
theorem count_le {α : Type} {p q : α → Bool} (l : List α)
    (h : ∀ i ∈ l, p i=true → q i=true) : count p l ≤ count q l := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    exact Nat.add_le_add (one_le (h i (by simp)))
      (ih (fun j hj => h j (by simp [hj])))

theorem sub_bit {x y : M} (h : sub x y=true) {i : Nat} (hi : i ∈ sites)
    (hx : bit x i=true) : bit y i=true := by
  have z := (List.all_eq_true.mp h) i hi
  simpa [hx] using z

def base (A : List M) (i : Nat) : Nat := count (fun p =>
  edge A i p.1 && edge A i p.2 && edge A p.1 p.2) pairs

def arm (A : List M) (x : M) (i : Nat) : Nat := count (fun j =>
  bit x i && bit x j && edge A i j) sites

def rank (A : List M) (c d : M) (i : Nat) := base A i + arm A c i +
  arm A d i + one (bit c i && bit d i)

theorem arm_le (A : List M) {x y : M} (h : sub x y=true) {i : Nat} (hi : i ∈ sites) :
    arm A x i ≤ arm A y i := by
  apply count_le
  intro j hj hit
  simp only [Bool.and_eq_true] at hit ⊢
  exact ⟨⟨sub_bit h hi hit.1.1, sub_bit h hj hit.1.2⟩, hit.2⟩

theorem rank_le (A : List M) {c d C D : M} (hc : sub c C=true) (hd : sub d D=true)
    {i : Nat} (hi : i ∈ sites) : rank A c d i ≤ rank A C D i := by
  have both : one (bit c i && bit d i) ≤ one (bit C i && bit D i) := by
    apply one_le
    simp only [Bool.and_eq_true]
    intro h
    exact ⟨sub_bit hc hi h.1, sub_bit hd hi h.2⟩
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (arm_le A hc hi) _) (arm_le A hd hi)) both

def two (x y z : Bool) : Bool := (x&&y)||(x&&z)||(y&&z)
def pairOK (A : List M) (x : M) : Bool := pairs.any fun p => sites.all fun i =>
  (i==p.1)||(i==p.2)||two (bit x i) (edge A i p.1) (edge A i p.2)
def threeOK (A : List M) (d : M) : Bool := triples.any fun t =>
  (bit d t.1 || bit d t.2.1 || bit d t.2.2) && sites.all fun i =>
    (i==t.1)||(i==t.2.1)||(i==t.2.2)||two (edge A i t.1) (edge A i t.2.1) (edge A i t.2.2)
def goodC := pairOK
def goodD (A : List M) (d : M) : Bool := pairOK A d || threeOK A d

def cover (good : M → Bool) (maxima : List M) : Bool :=
  (List.finRange 128).all fun x => good x || maxima.any (sub x)
def low (A Cs Ds : List M) : Bool := Cs.all fun c => Ds.all fun d =>
  sites.any fun i => decide (rank A c d i < 4)
def Certified (A Cs Ds : List M) : Bool :=
  cover (goodC A) Cs && cover (goodD A) Ds && low A Cs Ds

theorem get_max (good : M → Bool) (maxima : List M)
    (h : cover good maxima=true) (x : M) (bad : good x=false) :
    ∃ u ∈ maxima, sub x u=true := by
  have v := (List.all_eq_true.mp h) x (by simp)
  have ex : maxima.any (sub x)=true := by simpa [bad] using v
  exact List.any_eq_true.mp ex

/-- The list of maxima and site representatives need not be trusted. All three
finite checks are part of Certified, including coverage of every contact mask. -/
theorem law_of_certified (A Cs Ds : List M) (h : Certified A Cs Ds=true)
    (c d : M) (floor : ∀ i ∈ sites, 4 ≤ rank A c d i) :
    goodC A c=true ∨ goodD A d=true := by
  unfold Certified at h
  simp only [Bool.and_eq_true] at h
  cases gc : goodC A c with
  | true => exact Or.inl rfl
  | false =>
    cases gd : goodD A d with
    | true => exact Or.inr rfl
    | false =>
      obtain ⟨C,hC,sc⟩ := get_max _ _ h.1.1 c gc
      obtain ⟨D,hD,sd⟩ := get_max _ _ h.1.2 d gd
      have row := (List.all_eq_true.mp h.2) C hC
      have entry := (List.all_eq_true.mp row) D hD
      obtain ⟨i,hi,small⟩ := List.any_eq_true.mp entry
      have top : rank A C D i < 4 := of_decide_eq_true small
      have bottom := floor i hi
      have mid := rank_le A sc sd hi
      omega

#print axioms count_le
#print axioms rank_le
#print axioms law_of_certified
def k43 : List M := [112,112,112,112,15,15,15]
def k43C : List M := [31,47,79,115,117,118,121,122,124]
def k43D : List M := [15]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem check_k43 : Certified k43 k43C k43D=true := by decide +kernel
theorem law_k43 (c d : M) (h : ∀ i ∈ sites, 4 ≤ rank k43 c d i) :
    goodC k43 c=true ∨ goodD k43 d=true :=
  law_of_certified _ _ _ check_k43 c d h
#print axioms check_k43
#print axioms law_k43
end Formal384b.K7MaxCertificate
