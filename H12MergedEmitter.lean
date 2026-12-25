module

public import H12Profile1026VerifiedSource

@[expose] public section
namespace H12Merged
open H12Profile1026Emitter (V Signed CNF P N eid pairs base keepRows outs wid keeperBlock degreeBlock holds)

/- 0 and 1 are adjacent anchors. Triangle 0,2,3 is real, but 1,2 is
   absent. No assumption on 1,3 or any of the other seven labels. -/
def pins : CNF := [[P 2],[P 3],[P 20],[N 11]]
def swaps : List (V × V) := [(4,5),(5,6),(6,7),(7,8),(8,9),(9,10)]
def swapAt (r : Nat) := swaps[r]?.getD (0,0)
def compareSites (r : Nat) := ([3,4,5,6,7,8,9,10] : List V).filter
  (fun x => decide (x ≠ (swapAt r).1 ∧ x ≠ (swapAt r).2))
def u (r j : Nat) := eid ((compareSites r)[j]?.getD 0) (swapAt r).1
def v (r j : Nat) := eid ((compareSites r)[j]?.getD 0) (swapAt r).2
def aux (r j : Nat) := 2072+6*r+j
def lexTriple (r j : Nat) : CNF :=
  let pre := if j=0 then [] else [N (aux r (j-1))]
  [pre ++ [N (u r j),P (v r j)],
   pre ++ [P (u r j),P (v r j),P (aux r j)],
   pre ++ [N (u r j),N (v r j),P (aux r j)]]
def lex : CNF := (List.range 6).flatMap (fun r =>
  (List.range 6).flatMap (fun j => lexTriple r j))
def full : CNF := base ++ pins ++ lex

def keepAt (D : List V) : CNF :=
  ((outs D).flatMap (fun x => (pairs D).map (fun yz =>
    [N (wid D x),N (eid x yz.1),N (eid x yz.2)]))) ++
  [(outs D).map (fun x => P (wid D x))]

def fromKeeper (offset : Nat) := (keepRows.drop offset).flatMap keepAt
def tailRows := pins ++ lex

theorem keeperModel {w : Nat → Bool} (model : holds w full) (offset : Nat) :
    holds w (fromKeeper offset) := by
  intro c hc
  obtain ⟨D,hD,inside⟩ := List.mem_flatMap.mp hc
  have ck : c ∈ keeperBlock := by
    change c ∈ keepRows.flatMap keepAt
    exact List.mem_flatMap.mpr ⟨D,List.mem_of_mem_drop hD,inside⟩
  apply model c
  simp only [full,base,List.mem_append,ck,or_true,true_or]

theorem tailModel {w : Nat → Bool} (model : holds w full) : holds w tailRows := by
  intro c hc
  apply model c
  simp only [full,List.append_assoc]
  exact List.mem_append.mpr (.inr hc)

#print axioms H12Merged.keeperModel
#print axioms H12Merged.tailModel
end H12Merged
