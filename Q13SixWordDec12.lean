module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7AuthenticPackedRankTransportAlignedDec12

@[expose] public section

/-! One bit in a natural number per assignment to 18 cross edges.
No external code or additional axiom is used by the checking predicate. -/
namespace Formal384b.Q13SixWord
open K7AtlasCover (rawEdge)
open K7PhysicalRank (pairs)
set_option maxRecDepth 16000
def stripe (n : Nat) : Nat := (1 <<< (1 <<< n)) - 1
def full : Nat := stripe 18
def lit (b : Bool) : Nat := if b then full else 0
def col : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i =>
    if i = n then stripe n <<< (1 <<< n)
    else let x := col n i; (x &&& stripe n) ||| (x <<< (1 <<< n))

def upper (g h t i j : Nat) : Nat :=
  if j < 6 then lit (rawEdge 6 g i j)
  else if i < 6 then if j < 9 then col 18 (i + 6*(j-6)) else 0
  else if j < 9 then lit (rawEdge 3 h (i-6) (j-6))
  else if i < 9 then
    if j < 11 then
      if i = 6 then full
      else if i = 7 then lit (decide (j = 9))
      else lit (t.testBit (j-9))
    else 0
  else full

def adj (g h t i j : Nat) :=
  if i < j then upper g h t i j else if j < i then upper g h t j i else 0

def ge : List Nat → Nat → Nat
  | [], k => if k = 0 then full else 0
  | x::xs, k =>
    if k = 0 then full
    else if x = 0 then ge xs k
    else if x = full then ge xs (k-1)
    else ge xs k ||| (x &&& ge xs (k-1))

abbrev Tri := Nat × Nat × Nat
def pool : List Tri := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,1,8),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,2,7),(0,2,8),(0,3,4),(0,3,5),(0,3,6),(0,3,7),(0,3,8),(0,4,5),(0,4,6),(0,4,7),(0,4,8),(0,5,6),(0,5,7),(0,5,8),(0,6,7),(0,6,8),(0,7,8),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,7),(1,2,8),(1,3,4),(1,3,5),(1,3,6),(1,3,7),(1,3,8),(1,4,5),(1,4,6),(1,4,7),(1,4,8),(1,5,6),(1,5,7),(1,5,8),(1,6,7),(1,6,8),(1,7,8),(2,3,4),(2,3,5),(2,3,6),(2,3,7),(2,3,8),(2,4,5),(2,4,6),(2,4,7),(2,4,8),(2,5,6),(2,5,7),(2,5,8),(2,6,7),(2,6,8),(2,7,8),(3,4,5),(3,4,6),(3,4,7),(3,4,8),(3,5,6),(3,5,7),(3,5,8),(3,6,7),(3,6,8),(3,7,8),(4,5,6),(4,5,7),(4,5,8),(4,6,7),(4,6,8),(4,7,8),(5,6,7),(5,6,8),(5,7,8),(6,7,8)]
abbrev Rel := Nat → Nat → Nat
def pays (J : Rel) (T : Tri) (i : Nat) : Nat :=
  if i = T.1 ∨ i = T.2.1 ∨ i = T.2.2 then full
  else ge [J i 9,J i 10,J i T.1,J i T.2.1,J i T.2.2] 2
def join : List Nat → Nat
  | [] => 0
  | x::xs => x ||| join xs
def meet : List Nat → Nat
  | [] => full
  | x::xs => x &&& meet xs
def winners (J : Rel) : Nat :=
  join (pool.map fun T => meet ((List.range 9).map (pays J T)))
def tris (J : Rel) (i : Nat) : List Nat :=
  (pairs (List.range 12)).map fun p => J i p.1 &&& J i p.2 &&& J p.1 p.2
def conflict (J : Rel) (k : Nat) : Nat :=
  ge ((List.range 11).map fun i => full ^^^ ge (tris J i) (k+2)) (k+1)
def rejects (J : Rel) := join ((List.range 6).map (conflict J))
def check (g h t : Nat) : Bool :=
  let J := adj g h t
  (winners J ||| rejects J) == full
end Formal384b.Q13SixWord
