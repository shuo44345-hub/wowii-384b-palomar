module

public import Q13K7AtlasRowCoverageKernelSpacingDec12

@[expose] public section
/-! An adaptive exhaustive test. Its three branches assign the exact
increment at a single vertex. Only the order of tests, guards, and
an optional endpoint to exclude are supplied by the searcher. -/
namespace Formal384b.OddTest
open K7AtlasCover (rawEdge)
set_option maxHeartbeats 240000
abbrev Row := Nat × Nat
abbrev Path := List Row
abbrev Guard := List Nat
abbrev Matrix := Nat → Nat → Bool

inductive Tree where
  | z
  | empty
  | save (K : Guard)
  | use (i e : Nat) (ks : List Guard)
  | cut (i : Nat) (a b c : Tree)

def ranks (h : Nat) (A : Matrix) (i : Nat) : Nat :=
  ((List.finRange h).flatMap fun x =>
    (List.finRange h).filter fun y =>
      decide (x.val < y.val) && A i x.val && A i y.val && A x.val y.val).length

def prev (L : Path) (i k : Nat) : Bool :=
  decide (k = 0) || L.any (fun a => a.1 == i && decide (k ≤ a.2))

def allowed (R : Nat → Nat) (L : Path) (i k : Nat) : Bool :=
  decide (2 ≤ R i + k) && L.all (fun p =>
    decide (i = p.1 ∨ (R i + k ≠ R p.1 + p.2 ∧ (k < 2 ∨ p.2 < 2))))

def possible (h : Nat) (A : Matrix) (L : Path) (K : Guard) : Bool :=
  decide K.Nodup && K.all (fun j => decide (j < h)) &&
    (List.range h).all (fun i => K.contains i || prev L i (2 - (K.filter (A i)).length))

def ear (h : Nat) (A : Matrix) (L : Path) (i e : Nat) (ks : List Guard) : Bool :=
  decide (i < h) && decide (e < h) && prev L i 1 &&
  (List.range h).all (fun j =>
    !(i == j || A i j) || L.contains (j,0) || (prev L i 2 && (j == i || j == e)) ||
    ks.any (fun K => K.contains i && K.contains j && decide (2*K.length ≤ h) &&
      possible h A L K))

def accept (h : Nat) (A : Matrix) (R : Nat → Nat) (L : Path) : Tree → Bool
  | .z => false
  | .empty => (List.range h).all (fun i => L.contains (i,0))
  | .save K => decide (2*K.length+2 ≤ h) && possible h A L K
  | .use i e ks => ear h A L i e ks
  | .cut i a b c => decide (i < h) &&
      (!allowed R L i 0 || accept h A R ((i,0)::L) a) &&
      (!allowed R L i 1 || accept h A R ((i,1)::L) b) &&
      (!allowed R L i 2 || accept h A R ((i,2)::L) c)

def test (h g : Nat) (T : Tree) : Bool :=
  accept h (rawEdge h g) (ranks h (rawEdge h g)) [] T

def Certified (h : Nat) (cat : List Nat) : Prop :=
  ∀ g ∈ cat, ∃ T, test h g T = true

theorem cons {h g : Nat} {cat : List Nat} {T : Tree}
    (hit : test h g T = true) (rest : Certified h cat) : Certified h (g::cat) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | h'
  · exact ⟨T,hit⟩
  exact rest j h'

theorem nil (h : Nat) : Certified h [] := by simp [Certified]

theorem join {h : Nat} {a b : List Nat} (x : Certified h a) (y : Certified h b) :
    Certified h (a ++ b) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (x j) (y j)

theorem bundle {h : Nat} {rows : List (Nat × Tree)}
    (ok : rows.all (fun p => test h p.1 p.2) = true) :
    Certified h (rows.map Prod.fst) := by
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  exact ⟨p.2,List.all_eq_true.mp ok p hp⟩

#print axioms bundle
end Formal384b.OddTest
