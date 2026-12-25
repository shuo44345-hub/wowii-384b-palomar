module

public import Q13SixWordDec12

@[expose] public section
namespace Formal384b.Q13SixWord
def shapes : List (Nat × Nat) :=
  [(1,1),(3,1),(4,1),(5,1),(6,1),(7,1),(1,2),(5,2),
   (1,3),(3,3),(4,3),(5,3),(6,3),(7,3)]
def Valid (T : Tri) : Prop := T.1 < T.2.1 ∧ T.2.1 < T.2.2 ∧ T.2.2 < 9
instance (T : Tri) : Decidable (Valid T) := by unfold Valid; infer_instance

/-- A row lists only triples and rank tests needed for that six-point graph.
Every single bit position must still be covered by the checked witnesses. -/
structure Row where
  h : Nat
  t : Nat
  choices : List Tri
  tests : List (Nat × Nat)

def sectionBad (J : Rel) (s : Nat × Nat) :=
  if s.1 < 6 then
    ge (((List.range 11).filter (Nat.testBit s.2)).map fun i =>
      full ^^^ ge (tris J i) (s.1+2)) (s.1+1)
  else 0
def paysAll (J : Rel) (T : Tri) :=
  if Valid T then meet ((List.range 9).map (pays J T)) else 0
def verifies (g : Nat) (r : Row) : Bool :=
  let J := adj g r.h r.t
  ((join (r.choices.map (paysAll J)) ||| join (r.tests.map (sectionBad J))) == full)
def leftShapes (g : Nat) :=
  shapes.filter (fun r => !(g == 1783 && r.1 == 7 && r.2 == 3))
def covers (g : Nat) (rs : List Row) : Bool :=
  ((rs.map (fun r => (r.h,r.t))) == leftShapes g) && rs.all (verifies g)
end Formal384b.Q13SixWord
