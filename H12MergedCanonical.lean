module

public import H12MergedEmitter
public import H12Physical1026

@[expose] public section

namespace H12Merged
open H12Profile1026Emitter (V Signed CNF P N eid pairs base keepRows outs wid keeperBlock
  degreeBlock holds sat truth)
open H12LexMinMatrix (Graph pull)
def before (w : Nat → Bool) (r : Nat) : Nat → Bool
  | 0 => true
  | j+1 => before w r j && (w (u r j) == w (v r j))
/- Ordinary incidence-word lex order, with false before true: if all preceding
   sites agree, a true bit may not precede a false bit. No auxiliary bits,
   purported SAT model or CNF rows appear in the canonicality premise. -/
def canonical (w : Nat → Bool) :=
  ∀ r, r < 6 → ∀ j, j < 6 → before w r j = true →
    w (u r j) = true → w (v r j) = true
def extendLex (w : Nat → Bool) (i : Nat) : Bool :=
  if i < 2072 then w i else before w ((i-2072)/6) (((i-2072)%6)+1)


def checkRow (word : Nat → Bool) (c : List Signed) := c.any (truth word)
theorem fresh (w : Nat → Bool) (r j : Nat) (j6 : j<6) :
    extendLex w (aux r j) = before w r (j+1) := by
  have large : ¬2072+6*r+j < 2072 := by omega
  have quo : (2072+6*r+j-2072)/6 = r := by omega
  have rem : (2072+6*r+j-2072)%6 = j := by omega
  simp [extendLex,aux,large,quo,rem]

/- This small bound does not replay the 55-variable order check. Only
   the gap to the first lex auxiliary is needed here. -/
private theorem uidLow (r j : Nat) : u r j < 2072 ∧ v r j < 2072 := by
  have small : ∀ x y : V, eid x y < 2072 := by decide
  exact ⟨small _ _,small _ _⟩
private theorem unswitched (w : Nat → Bool) (r j : Nat) :
    extendLex w (u r j) = w (u r j) ∧ extendLex w (v r j) = w (v r j) := by
  have hh := uidLow r j
  exact ⟨if_pos hh.1,if_pos hh.2⟩

private theorem triples (w : Nat → Bool) (can : canonical w) (r j : Nat)
    (r6 : r<6) (j6 : j<6) :
    (lexTriple r j).all (checkRow (extendLex w)) = true := by
  have step := can r r6 j j6
  obtain ⟨fixU,fixV⟩ := unswitched w r j
  have newZ := fresh w r j j6
  rw [before] at newZ
  cases j with
  | zero =>
    have pre : before w r 0 = true := rfl
    cases a : w (u r 0) <;> cases b : w (v r 0) <;>
      simp_all [lexTriple,checkRow,truth,P,N]
  | succ k =>
    have hk : k < 6 := by omega
    have prev := fresh w r k hk
    cases h : before w r (k+1) <;> cases a : w (u r (k+1)) <;> cases b : w (v r (k+1)) <;>
      simp_all [lexTriple,checkRow,truth,P,N]

theorem incidenceLexEmits (w : Nat → Bool) (can : canonical w) :
    (∀ i, i ≤ 2071 → extendLex w i = w i) ∧ holds (extendLex w) lex := by
  constructor
  · intro i hi
    exact if_pos (by omega)
  · intro c hc
    obtain ⟨r,hr,rmem⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,hj,cm⟩ := List.mem_flatMap.mp rmem
    have good := List.all_eq_true.mp (triples w can r j
      (List.mem_range.mp hr) (List.mem_range.mp hj)) c cm
    exact List.any_eq_true.mp good



def site (r j : Nat) : V := (compareSites r)[j]?.getD 0

private theorem beforeEq (w : Nat → Bool) (r j : Nat) (hb : before w r j = true) :
    ∀ k, k < j → w (u r k) = w (v r k) := by
  induction j with
  | zero => exact fun k hk => False.elim (Nat.not_lt_zero k hk)
  | succ j ih =>
    have b := Bool.and_eq_true_iff.mp hb
    intro k hk
    by_cases lt : k < j
    · exact ih b.1 k lt
    · have kj : k = j := by omega
      subst k
      exact eq_of_beq b.2


def color (x : V) : Nat := if x.val < 4 then x.val else 4
def mute (G : Graph) : Graph := fun i j => if i=2 ∨ j=2 then false else G i j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem siteInfo : ∀ r : Fin 6, ∀ j : Fin 6,
    2 ≤ (swapAt r.val).1 ∧ (swapAt r.val).1 < (swapAt r.val).2 ∧
    (swapAt r.val).1 ≠ 2 ∧ (swapAt r.val).2 ≠ 2 ∧
    color (swapAt r.val).1 = color (swapAt r.val).2 ∧
    2 ≤ site r.val j.val ∧ site r.val j.val ≠ 2 ∧
    site r.val j.val ≠ (swapAt r.val).1 ∧ site r.val j.val ≠ (swapAt r.val).2 ∧
    ∀ y : V, 2 ≤ y → y ≠ 2 → y < site r.val j.val → y ≠ (swapAt r.val).1 →
      y ≠ (swapAt r.val).2 → ∃ k : Fin 6, k.val < j.val ∧ site r.val k.val = y := by
  decide

theorem physicalOrder (G : Graph) (ordered : H12LexMinMatrix.canonical (mute G) color)
    (w : Nat → Bool) (edges : ∀ x y : V, x ≠ y → w (eid x y) = G x y) :
    canonical w := by
  have real (i j : V) (i2 : i ≠ 2) (j2 : j ≠ 2) (ij : i ≠ j) :
      w (eid i j) = mute G i j := by simp [mute,i2,j2,edges _ _ ij]
  intro r hr j hj hb ha
  obtain ⟨lo,pq,p2,q2,colors,low,x2,xp,xq,earlier⟩ := siteInfo ⟨r,hr⟩ ⟨j,hj⟩
  change w (eid (site r j) (swapAt r).1) = true at ha
  change w (eid (site r j) (swapAt r).2) = true
  rw [real _ _ x2 p2 xp] at ha
  rw [real _ _ x2 q2 xq]
  refine ordered _ _ lo pq colors _ low xp xq ?_ ha
  intro y hy less yp yq
  by_cases y2 : y = 2
  · subst y; simp [mute]
  obtain ⟨k,lt,eq⟩ := earlier y hy y2 less yp yq
  have equal := beforeEq w r j hb k.val lt
  change w (eid (site r k.val) (swapAt r).1) = w (eid (site r k.val) (swapAt r).2) at equal
  change site r k.val = y at eq
  rw [eq,real _ _ y2 p2 yp,real _ _ y2 q2 yq] at equal
  exact equal

/- Sorting is performed on the actual graph with incidences of label 2
   masked only for the choice of order. The original edges remain intact
   in the transported graph, all degree tests, and every keeper row. -/
theorem representative (G : Graph) (sym : ∀ i j, G i j = G j i) :
    ∃ σ : Equiv.Perm V, σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧
      H12LexMinMatrix.canonical (mute (pull G σ)) color := by
  have ms (x y : V) : mute G x y = mute G y x := by simp only [mute,or_comm,sym x y]
  obtain ⟨σ,hs,order⟩ := H12LexMinMatrix.canonicalRepresentative (mute G) ms color
  have low : ∀ i j : V, color i = color j → j.val < 4 → i = j := by decide
  have f2 := low _ 2 (hs 2) (by decide)
  have eq : pull (mute G) σ = mute (pull G σ) := by
    funext x y
    have claim (x : V) : σ x = 2 ↔ x = 2 := by
      constructor
      · intro h; exact σ.injective (h.trans f2.symm)
      · intro h; subst x; exact f2
    simp only [pull,mute,claim]
  rw [eq] at order
  exact ⟨σ,low _ 0 (hs 0) (by decide),low _ 1 (hs 1) (by decide),f2,
    low _ 3 (hs 3) (by decide),order⟩

#print axioms H12Merged.representative
#print axioms H12Merged.physicalOrder
#print axioms H12Merged.incidenceLexEmits
end H12Merged
