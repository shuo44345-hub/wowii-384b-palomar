module

public import H12Profile1026VerifiedSource

@[expose] public section
namespace H12Profile1080
open H12Profile1026Emitter (V Signed CNF P N eid pairs base keepRows outs wid keeperBlock degreeBlock holds)
def roles : CNF :=
  [[P 2],
   [P 3],
   [P 4],
   [P 5],
   [P 6],
   [P 7],
   [P 8],
   [P 9],
   [P 10],
   [N 11],
   [P 12],
   [P 13],
   [P 14],
   [P 15],
   [P 16],
   [P 17],
   [P 18],
   [P 19]]
def threshold : CNF :=
  [[P 2072],
   [P 2072,P 2073],
   [N 2072,N 20,P 2073],
   [N 2073,N 2072,P 20],
   [N 2073,P 2074],
   [N 2072,N 21,P 2074],
   [N 2074,P 2073,P 2072],
   [N 2074,P 2073,P 21],
   [N 2074,P 2075],
   [N 2072,N 22,P 2075],
   [N 2075,P 2074,P 2072],
   [N 2075,P 2074,P 22],
   [N 2075,P 2076],
   [N 2072,N 23,P 2076],
   [N 2076,P 2075,P 2072],
   [N 2076,P 2075,P 23],
   [N 2076,P 2077],
   [N 2072,N 24,P 2077],
   [N 2077,P 2076,P 2072],
   [N 2077,P 2076,P 24],
   [N 2077,P 2078],
   [N 2072,N 25,P 2078],
   [N 2078,P 2077,P 2072],
   [N 2078,P 2077,P 25],
   [N 2078,P 2079],
   [N 2072,N 26,P 2079],
   [N 2079,P 2078,P 2072],
   [N 2079,P 2078,P 26],
   [N 2079,P 2080],
   [N 2072,N 27,P 2080],
   [N 2080,P 2079,P 2072],
   [N 2080,P 2079,P 27],
   [P 2080]]
def swaps : List (V×V) := pairs [3,4,5,6,7,8,9,10]
def swapAt (r : Nat) := swaps[r]?.getD (0,0)
def compareSites (r : Nat) := ([2,3,4,5,6,7,8,9,10] : List V).filter
  (fun x => decide (x ≠ (swapAt r).1 ∧ x ≠ (swapAt r).2))
def u (r j : Nat) := eid ((compareSites r)[j]?.getD 0) (swapAt r).1
def v (r j : Nat) := eid ((compareSites r)[j]?.getD 0) (swapAt r).2
def aux (r j : Nat) := 2081+7*r+j
def lexTriple (r j : Nat) : CNF :=
  let pre := if j=0 then [] else [N (aux r (j-1))]
  [pre ++ [N (u r j),P (v r j)],
   pre ++ [P (u r j),P (v r j),P (aux r j)],
   pre ++ [N (u r j),N (v r j),P (aux r j)]]
def lex : CNF := (List.range 28).flatMap (fun r =>
  (List.range 7).flatMap (fun j => lexTriple r j))
def full : CNF := base ++ roles ++ threshold ++ lex

end H12Profile1080
