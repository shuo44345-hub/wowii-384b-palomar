module

public import H12TwoFrame
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn)
variable {n : Nat}

abbrev Pick (n : Nat) := (Fin n × Fin n) × Finset (Fin n)

def menu (P R V : Finset (Fin n)) := (P ×ˢ R) ×ˢ V.powersetCard 2

def chosen (a : Pick n) := insert a.1.1 (insert a.1.2 a.2)

def chargeAt (G : Graph n) (x : Fin n) (c : Bool) (a : Pick n) :=
  c.toNat + (G.adj x a.1.1).toNat + (G.adj x a.1.2).toNat + degreeOn G a.2 x

theorem wholeNeighbors (G : Graph n) (x : Fin n) (V T : Finset (Fin n))
    (sub : T ⊆ neigh G x V) : degreeOn G T x = T.card := by
  have e : neigh G x T = T := Finset.filter_eq_self.mpr
    (fun y hy => (Finset.mem_filter.mp (sub hy)).2)
  exact congrArg Finset.card e

theorem twoRowCover (G : Graph n) (x : Fin n) (P R V : Finset (Fin n))
    (p2 : P.card = 2) (r2 : R.card = 2) (v4 : V.card = 4) (c : Bool) :
    ((menu P R V).filter (fun a => chargeAt G x c a < 2)).card ≤
      twoCost c (degreeOn G P x) (degreeOn G R x) (degreeOn G V x) := by
  let A := avoid G x P
  let B := avoid G x R
  let I := neigh G x P
  let J := neigh G x R
  let Z := (avoid G x V).powersetCard 2
  let M := V.powersetCard 2 \ (neigh G x V).powersetCard 2
  let L := if c then Z else M
  let K := if c then ∅ else Z
  let X := A ×ˢ B
  let Y := (I ×ˢ B) ∪ (A ×ˢ J)
  have sub : ((menu P R V).filter (fun a => chargeAt G x c a < 2)) ⊆
      (X ×ˢ L) ∪ (Y ×ˢ K) := by
    rintro ⟨⟨p,r⟩,T⟩ h
    obtain ⟨inside,low⟩ := Finset.mem_filter.mp h
    obtain ⟨pr,t⟩ := Finset.mem_product.mp inside
    obtain ⟨hp,hr⟩ := Finset.mem_product.mp pr
    obtain ⟨tv,tc⟩ := Finset.mem_powersetCard.mp t
    have free (z : degreeOn G T x = 0) : T ∈ Z :=
      Finset.mem_powersetCard.mpr ⟨avoidIfZero G x V T tv z,tc⟩
    change c.toNat + (G.adj x p).toNat + (G.adj x r).toNat + degreeOn G T x < 2 at low
    have first (e : G.adj x p = false) : p ∈ A := (memAvoid G x p P).mpr ⟨hp,by simp [e]⟩
    have second (e : G.adj x r = false) : r ∈ B := (memAvoid G x r R).mpr ⟨hr,by simp [e]⟩
    cases a : G.adj x p <;> cases b : G.adj x r
    · apply Finset.mem_union.mpr
      left
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨first a,second b⟩,?_⟩
      cases c with
      | true =>
        change T ∈ Z
        simp [a,b] at low
        exact free (by omega)
      | false =>
        apply Finset.mem_sdiff.mpr
        refine ⟨t,?_⟩
        intro all
        have good : degreeOn G T x = 2 :=
          (wholeNeighbors G x V T (Finset.mem_powersetCard.mp all).1).trans
            (Finset.mem_powersetCard.mp all).2
        simp [a,b,good] at low
    · apply Finset.mem_union.mpr
      right
      refine Finset.mem_product.mpr ⟨Finset.mem_union.mpr (Or.inr
        (Finset.mem_product.mpr ⟨first a,Finset.mem_filter.mpr ⟨hr,b⟩⟩)),?_⟩
      cases c <;> simp [a,b] at low
      exact free (by omega)
    · apply Finset.mem_union.mpr
      right
      refine Finset.mem_product.mpr ⟨Finset.mem_union.mpr (Or.inl
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp,a⟩,second b⟩)),?_⟩
      cases c <;> simp [a,b] at low
      exact free (by omega)
    · simp [a,b] at low
      omega
  have zc : Z.card = (4-degreeOn G V x).choose 2 := by
    rw [Finset.card_powersetCard,sizeAvoid,v4]
  have inside : (neigh G x V).powersetCard 2 ⊆ V.powersetCard 2 := by
    intro T t
    obtain ⟨subT,ct⟩ := Finset.mem_powersetCard.mp t
    exact Finset.mem_powersetCard.mpr ⟨subT.trans (Finset.filter_subset _ _),ct⟩
  have mc : M.card = 6-(degreeOn G V x).choose 2 := by
    rw [Finset.card_sdiff_of_subset inside,Finset.card_powersetCard,
      Finset.card_powersetCard,sizeNeigh,v4]
    rfl
  have xc : X.card = (2-degreeOn G P x)*(2-degreeOn G R x) := by
    rw [Finset.card_product,sizeAvoid,sizeAvoid,p2,r2]
  have yc : Y.card ≤ degreeOn G P x*(2-degreeOn G R x) +
      (2-degreeOn G P x)*degreeOn G R x := by
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_product,Finset.card_product,sizeAvoid,sizeAvoid,sizeNeigh,sizeNeigh,p2,r2]
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product,xc,Finset.card_product]
  cases c
  · change _ * M.card + Y.card * Z.card ≤ _
    rw [mc,zc]
    exact Nat.add_le_add Nat.le.refl (Nat.mul_le_mul_right _ yc)
  · simp [L,K,zc,twoCost]

#print axioms Formal384b.H12Two.twoRowCover
end Formal384b.H12Two
