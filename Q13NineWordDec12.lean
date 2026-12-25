module

public import Q13SixWordLogicDec12
public import Q13SixWordTinyDec12

@[expose] public section

/-! One word covers all 32768 ways of adjoining two sites to a seven-site
graph. Remote membership is NOT enumerated in the word. It is handled by
short case splits with locally checked exceptional rank obstructions. -/
namespace Formal384b.Q13NineWord
open Q13SixWord (Rel Tri Valid full lit col stripe ge join meet onBit)
open K7PhysicalRank (pairs)
open K7AtlasCover (rawEdge)
set_option maxRecDepth 16000

def span : List Nat := List.range 9
def upper (g i j : Nat) : Nat :=
  if j < 7 then lit (rawEdge 7 g i j) else col 15 (i + 7*(j-7))
def adj (g i j : Nat) : Nat :=
  if i < j then upper g i j else if j < i then upper g j i else 0

def triangles (J : Rel) (i : Nat) : List Nat :=
  (pairs span).map fun p => J i p.1 &&& J i p.2 &&& J p.1 p.2
def card (p : Nat) (L : List Nat) := (L.filter (onBit p)).length
def rk (J : Rel) (p i : Nat) := card p (triangles J i)
def dg (J : Rel) (p i : Nat) (S : List Nat) := card p (S.map (J i))
def outside (R : Nat → Bool) := span.filter (fun x => !(R x))
def ceiling (J : Rel) (p : Nat) (R : Nat → Bool) (i : Nat) : Nat :=
  if R i then rk J p i else rk J p i + 2 * dg J p i (outside R) + 1
def bill (J : Rel) (p : Nat) (R : Nat → Bool) (i : Nat) : Nat :=
  if R i then 2 else if dg J p i span ≤ 1 then 0 else 1

structure Law (J : Rel) (p : Nat) (R : Nat → Bool) : Prop where
  floor : ∀ i < 9, R i = true → 2 ≤ rk J p i
  separate : ∀ i < 9, R i = true → ∀ j < 9, R j = true → rk J p i = rk J p j → i = j
  capacity : ∀ k, (span.filter fun i => decide (ceiling J p R i ≤ k+1)).length ≤ k

def Fits (J : Rel) (p : Nat) (R : Nat → Bool) : Prop :=
  ∃ T : Tri, Valid T ∧ ∀ i < 9, i ≠ T.1 → i ≠ T.2.1 → i ≠ T.2.2 →
    bill J p R i ≤ dg J p i [T.1,T.2.1,T.2.2]

def atMost (L : List Nat) (k : Nat) := full ^^^ ge L (k+1)
def permit (J : Rel) (B : List Nat) (T : Tri) (i : Nat) : Nat :=
  if i = T.1 ∨ i = T.2.1 ∨ i = T.2.2 then full
  else
    let L := [J i T.1,J i T.2.1,J i T.2.2]
    let waived := if i ∈ B then full else atMost (triangles J i) 1
    ge L 2 ||| (waived &&& (ge L 1 ||| atMost (span.map (J i)) 1))

def win (J : Rel) (B : List Nat) (T : Tri) :=
  if T.1 < T.2.1 ∧ T.2.1 < T.2.2 ∧ T.2.2 < 9
  then meet (span.map (permit J B T)) else 0

def same (J : Rel) (A : List Nat) (i j k : Nat) :=
  if i < 9 ∧ j < 9 ∧ i ≠ j ∧ i ∈ A ∧ j ∈ A then
    (atMost (triangles J i) k &&& ge (triangles J i) k) &&&
    (atMost (triangles J j) k &&& ge (triangles J j) k)
  else 0

def rest (A : List Nat) := span.filter fun j => decide (j ∉ A)
def small (J : Rel) (A : List Nat) (k : Nat) (t : Tri) : Nat :=
  if t.1 ∈ A then
    if t.2.1 ≤ k+1 then atMost (triangles J t.1) t.2.1 else 0
  else if t.2.1 + 2*t.2.2 ≤ k then
    atMost (triangles J t.1) t.2.1 &&& atMost ((rest A).map (J t.1)) t.2.2
  else 0

def thin (J : Rel) (A : List Nat) (k : Nat) (L : List Tri) :=
  if (L.map Prod.fst).Nodup ∧ k < L.length ∧ L.all (fun t => decide (t.1 < 9)) then
    meet (L.map (small J A k))
  else 0

inductive Cert where
  | pack (ts : List Tri)
  | tie (i j k : Nat)
  | cap (k : Nat) (ts : List Tri)
  | alt (a b : Cert)
  | cut (i : Nat) (a b : Cert)

def run (J : Rel) (A B : List Nat) : Cert → Nat
  | .pack ts => join (ts.map (win J B))
  | .tie i j k => same J A i j k
  | .cap k L => thin J A k L
  | .alt a b => run J A B a ||| run J A B b
  | .cut i a b => run J (i::A) B a &&& run J A (i::B) b
def check (g : Nat) (c : Cert) : Bool :=
  (stripe 15 &&& run (adj g) [] [] c) == stripe 15

end Formal384b.Q13NineWord
