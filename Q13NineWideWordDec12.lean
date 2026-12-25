module

public import Q13NineWordDec12

@[expose] public section

/-! A permitted extra unit of rank at a nonremote is charged only at an
automatically guarded site. Setting the bonus set empty recovers exactly
the original nine-site problem, with no extra assumption about U. -/
namespace Formal384b.Q13NineWord
open Q13SixWord (Rel Tri Valid full stripe ge join meet)
set_option maxRecDepth 16000

def total (J : Rel) (p : Nat) (R W : Nat → Bool) (i : Nat) :=
  ceiling J p R i + if W i then 1 else 0

structure Budget (J : Rel) (p : Nat) (R W : Nat → Bool) : Prop where
  disj : ∀ i < 9, W i = true → R i = false
  floor : ∀ i < 9, R i = true → 2 ≤ rk J p i
  separate : ∀ i < 9, R i = true → ∀ j < 9, R j = true → rk J p i = rk J p j → i = j
  capacity : ∀ k, (span.filter fun i => decide (total J p R W i ≤ k+1)).length ≤ k
  sparse : (∃ i < 9, W i = true) →
    (span.filter fun i => R i && decide (rk J p i ≤ 7)).length ≤ 5

def Granted (J : Rel) (p : Nat) (R W : Nat → Bool) : Prop :=
  ∃ T : Tri, Valid T ∧ ∀ i < 9, W i = false → i ≠ T.1 → i ≠ T.2.1 → i ≠ T.2.2 →
    bill J p R i ≤ dg J p i [T.1,T.2.1,T.2.2]

def freeWin (J : Rel) (B C : List Nat) (T : Tri) :=
  if T.1 < T.2.1 ∧ T.2.1 < T.2.2 ∧ T.2.2 < 9
  then meet ((rest C).map (permit J B T)) else 0

def cheap (J : Rel) (A D : List Nat) (k : Nat) (t : Tri) : Nat :=
  if t.1 ∈ A then
    if t.2.1 ≤ k+1 then atMost (triangles J t.1) t.2.1 else 0
  else if t.2.1 + 2*t.2.2 + (if t.1 ∈ D then 0 else 1) ≤ k then
    atMost (triangles J t.1) t.2.1 &&& atMost ((rest A).map (J t.1)) t.2.2
  else 0

def limited (J : Rel) (A D : List Nat) (k : Nat) (L : List Tri) :=
  if (L.map Prod.fst).Nodup ∧ k < L.length ∧ L.all (fun t => decide (t.1 < 9)) then
    meet (L.map (cheap J A D k))
  else 0

def six (J : Rel) (A C L : List Nat) :=
  if L.Nodup ∧ 5 < L.length ∧ L.all (fun i => decide (i < 9 ∧ i ∈ A)) ∧
      C.any (fun i => decide (i < 9)) then
    meet (L.map (fun i => atMost (triangles J i) 7))
  else 0

inductive Ticket where
  | pack (ts : List Tri)
  | tie (i j k : Nat)
  | cap (k : Nat) (ts : List Tri)
  | crowded (xs : List Nat)
  | alt (a b : Ticket)
  | cut (i : Nat) (a b : Ticket)
  | fee (i : Nat) (a b : Ticket)

/-- A and B are the confirmed remote and nonremote sites.
    C and D are the confirmed bonus and nonbonus sites. -/
def assess (J : Rel) (A B C D : List Nat) : Ticket → Nat
  | .pack ts => join (ts.map (freeWin J B C))
  | .tie i j k => same J A i j k
  | .cap k L => limited J A D k L
  | .crowded L => six J A C L
  | .alt a b => assess J A B C D a ||| assess J A B C D b
  | .cut i a b => assess J (i::A) B C D a &&& assess J A (i::B) C D b
  | .fee i a b => assess J A B (i::C) D a &&& assess J A B C (i::D) b

def accept (g : Nat) (c : Ticket) : Bool :=
  (stripe 15 &&& assess (adj g) [] [] [] [] c) == stripe 15

end Formal384b.Q13NineWord
