module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace H12Profile1026Emitter
abbrev V := Fin 11
abbrev Signed := Bool × Nat
abbrev CNF := List (List Signed)
def vs := List.finRange 11
def comb (k : Nat) (xs : List V) := (List.sublistsLen k xs).reverse
def pairs (xs : List V) := xs.flatMap fun p =>
  (xs.filter (fun q => decide (p<q))).map (fun q => (p,q))
def oi (x y : V) := x.val * (21-x.val)/2 + (y.val-x.val)
def eid (x y : V) := if x<y then oi x y else oi y x
def P (i : Nat) : Signed := (true,i)
def N (i : Nat) : Signed := (false,i)
def keepRows := (comb 5 vs).filter (fun D => D.contains 0 || D.contains 1)
def outs (D : List V) := vs.filter (fun x => !(D.contains x))
def wid (D : List V) (x : V) := 56+6*keepRows.idxOf D+(outs D).idxOf x
def degreeBlock : CNF := vs.flatMap fun x =>
  (comb 8 (vs.filter (fun y => decide (y≠x)))).map (fun U => U.map (fun y => P (eid x y)))
def keeperBlock : CNF := keepRows.flatMap fun D =>
  ((outs D).flatMap (fun x => (pairs D).map (fun yz =>
    [N (wid D x),N (eid x yz.1),N (eid x yz.2)]))) ++
  [(outs D).map (fun x => P (wid D x))]
def base : CNF := [[P 1]] ++ degreeBlock ++ keeperBlock
def roles : CNF :=
  [[P 2],[P 3],[P 4],[N 5],[N 6],[N 7],[N 8],[N 9],[N 10],
   [N 11],[P 12],[P 13],[N 14],[N 15],[N 16],[N 17],[N 18],[N 19]]
def threshold : CNF :=
  [[P 2072],[P 2072,P 2073],[N 2072,N 20,P 2073],
   [N 2073,N 2072,P 20],[N 2073,P 2074],[N 2072,N 21,P 2074],
   [N 2074,P 2073,P 2072],[N 2074,P 2073,P 21],[P 2074]]
def swaps : List (V×V) := pairs [3,4] ++ pairs [5,6,7,8,9,10]
def swapAt (r : Nat) := swaps[r]?.getD (0,0)
def compareSites (r : Nat) := ([2,3,4,5,6,7,8,9,10] : List V).filter
  (fun x => decide (x ≠ (swapAt r).1 ∧ x ≠ (swapAt r).2))
def u (r j : Nat) := eid ((compareSites r)[j]?.getD 0) (swapAt r).1
def v (r j : Nat) := eid ((compareSites r)[j]?.getD 0) (swapAt r).2
def aux (r j : Nat) := 2075+7*r+j
def lexTriple (r j : Nat) : CNF :=
  let pre := if j=0 then [] else [N (aux r (j-1))]
  [pre ++ [N (u r j),P (v r j)],
   pre ++ [P (u r j),P (v r j),P (aux r j)],
   pre ++ [N (u r j),N (v r j),P (aux r j)]]
def lex : CNF := (List.range 16).flatMap (fun r =>
  (List.range 7).flatMap (fun j => lexTriple r j))
def full : CNF := base ++ roles ++ threshold ++ lex

def truth (word : Nat → Bool) (l : Signed) := if l.1 then word l.2 else !(word l.2)
def sat (word : Nat → Bool) (c : List Signed) := ∃ l ∈ c, truth word l = true
def holds (word : Nat → Bool) (F : CNF) := ∀ c ∈ F, sat word c
def sideIn (d : V → Bool) := vs.filter d
def sideOut (d : V → Bool) := vs.filter (fun x => !(d x))
def valid (d : V → Bool) := (sideIn d).length = 5 ∧ (d 0 = true ∨ d 1 = true)
instance (d : V → Bool) : Decidable (valid d) :=
  inferInstanceAs (Decidable ((sideIn d).length = 5 ∧ (d 0 = true ∨ d 1 = true)))
def gwid (d : V → Bool) (x : V) := 56+6*keepRows.idxOf (sideIn d)+(sideOut d).idxOf x
def numeric (word : Nat → Bool) :=
  (∀ d, valid d → sat word ((sideOut d).map (fun x => P (gwid d x)))) ∧
  (∀ d, valid d → ∀ x, d x = false → ∀ y z : V, y < z → d y = true → d z = true →
    sat word [N (gwid d x),N (eid x y),N (eid x z)])
def degree (E : V → V → Bool) (x : V) :=
  ((Finset.univ.erase x).filter (fun y => E x y = true)).card


def before (w : Nat → Bool) (r : Nat) : Nat → Bool
  | 0 => true
  | j+1 => before w r j && (w (u r j) == w (v r j))
/- Ordinary incidence-word lex order, with false before true: if all preceding
   sites agree, a true bit may not precede a false bit. No auxiliary bits,
   purported SAT model or CNF rows appear in the canonicality premise. -/
def canonical (w : Nat → Bool) :=
  ∀ r, r < 16 → ∀ j, j < 7 → before w r j = true →
    w (u r j) = true → w (v r j) = true
def extendLex (w : Nat → Bool) (i : Nat) : Bool :=
  if i < 2075 then w i else before w ((i-2075)/7) (((i-2075)%7)+1)


def nbr (E : V → V → Bool) (x : V) := vs.filter (E x)
def rank (E : V → V → Bool) (x : V) := ((pairs (nbr E x)).filter (fun p => E p.1 p.2)).length
def rankWord (w : Nat → Bool) (i : Nat) := if i=2072 then true else if i=2073 then w 20 else
  if i=2074 then w 20 || w 21 else w i

structure Sources where
  bound : ∀ d, valid d → ∀ x, d x = false → gwid d x ≤ 2071
  initial : ∀ w E, (∀ x y : V, x ≠ y → w (eid x y) = E x y) →
    E 0 1 = true → (∀ x, 3 ≤ degree E x) → numeric w → holds w base
  rolesTrue : ∀ E w, (∀ x y : V, x ≠ y → w (eid x y) = E x y) →
    nbr E 0 = [1,2,3,4] → nbr E 1 = [0,3,4] → holds w roles
  rankTrue : ∀ E w, nbr E 0 = [1,2,3,4] → nbr E 1 = [0,3,4] →
    rank E 1 < rank E 0 → (∀ x y : V, x < y → w (eid x y) = E x y) →
    (∀ i, i ≤ 2071 → rankWord w i = w i) ∧ holds (rankWord w) threshold
  lexTrue : ∀ w, canonical w → (∀ i, i ≤ 2074 → extendLex w i = w i) ∧
    holds (extendLex w) lex

private theorem agreeSat {new old : Nat → Bool} {c : List Signed}
    (same : ∀ l ∈ c, new l.2 = old l.2) (good : sat old c) : sat new c := by
  obtain ⟨l,hl,lit⟩ := good
  refine ⟨l,hl,?_⟩
  simpa only [truth,same l hl] using lit

private theorem eBound : ∀ x y : V, eid x y ≤ 2071 := by decide

private theorem changeNumeric (S : Sources) {new old : Nat → Bool}
    (same : ∀ i, i ≤ 2071 → new i = old i) (oldN : numeric old) : numeric new := by
  constructor
  · intro d hd
    apply agreeSat _ (oldN.1 d hd)
    intro l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    have dx : d x = false := by simpa using (List.mem_filter.mp hx).2
    exact same _ (S.bound d hd x dx)
  · intro d hd x hx y z yz dy dz
    apply agreeSat _ (oldN.2 d hd x hx y z yz dy dz)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact same _ (S.bound d hd x hx)
    · exact same _ (eBound x y)
    · exact same _ (eBound x z)

private theorem lexAgrees (w w' : Nat → Bool) (same : ∀ i, i ≤ 2071 → w' i = w i)
    (can : canonical w) : canonical w' := by
  have au : ∀ r j, w' (u r j) = w (u r j) := fun _ _ => same _ (eBound _ _)
  have av : ∀ r j, w' (v r j) = w (v r j) := fun _ _ => same _ (eBound _ _)
  have prevAgree : ∀ r j, before w' r j = before w r j := by
    intro r j
    induction j with
    | zero => rfl
    | succ j ih => simp only [before,ih,au,av]
  intro r hr j hj b t
  rw [prevAgree] at b
  rw [au] at t
  rw [av]
  exact can r hr j hj b t

private theorem rankIDs : ∀ c ∈ threshold, ∀ l ∈ c, l.2 ≤ 2074 := by
  have h : threshold.all (fun c => c.all (fun l => decide (l.2 ≤ 2074))) = true := by decide
  intro c hc l hl
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) l hl)

/-- Full canonical countermodel inclusion for the concrete (1,0,2,6)
    bank, NOT a hypothesis that there exists a satisfying profile model.
    Builds the output assignment explicitly as rank circuit followed by
    lex gates and preserves all genuine edge and keeper-witness slots. -/
theorem physicalCountermodel1026 (S : Sources) (E : V → V → Bool) (word : Nat → Bool)
    (edges : ∀ x y : V, x ≠ y → word (eid x y) = E x y)
    (anchor : E 0 1 = true) (min3 : ∀ x, 3 ≤ degree E x)
    (h0 : nbr E 0 = [1,2,3,4]) (h1 : nbr E 1 = [0,3,4])
    (unequal : rank E 1 < rank E 0) (canon : canonical word) (bad : numeric word) :
    ∃ out : Nat → Bool, (∀ i, i ≤ 2071 → out i = word i) ∧ holds out full := by
  obtain ⟨rankFix,rankGood⟩ := S.rankTrue E word h0 h1 unequal
    (fun x y lt => edges x y (ne_of_lt lt))
  let out := extendLex (rankWord word)
  obtain ⟨lexFix,lexGood⟩ := S.lexTrue (rankWord word) (lexAgrees word (rankWord word) rankFix canon)
  have unchanged : ∀ i, i ≤ 2071 → out i = word i := by
    intro i small
    exact (lexFix i (by omega)).trans (rankFix i small)
  have eword : ∀ x y : V, x ≠ y → out (eid x y) = E x y := by
    intro x y ne
    exact (unchanged _ (eBound x y)).trans (edges x y ne)
  have init := S.initial out E eword anchor min3 (changeNumeric S unchanged bad)
  have roleGood := S.rolesTrue E out eword h0 h1
  have thresh : holds out threshold := by
    intro c hc
    exact agreeSat (fun l hl => lexFix _ (rankIDs c hc l hl)) (rankGood c hc)
  have joinTwo : ∀ f g : CNF, holds out f → holds out g → holds out (f++g) := by
    intro f g hf hg c cm
    exact (List.mem_append.mp cm).elim (hf c) (hg c)
  have whole := joinTwo base (roles ++ (threshold ++ lex)) init
    (joinTwo roles (threshold ++ lex) roleGood (joinTwo threshold lex thresh lexGood))
  exact ⟨out,unchanged,by simpa only [full,List.append_assoc] using whole⟩

end H12Profile1026Emitter

namespace H12TrueFin11TriangleRank
abbrev V := Fin 11
abbrev Edge := V → V → Bool
def verts := List.finRange 11
def nbr (E : Edge) (t : V) := verts.filter (E t)
def pairs (L : List V) := L.flatMap fun i => (L.filter (fun j => decide (i<j))).map (fun j => (i,j))
def neighborRank (E : Edge) (t : V) := ((pairs (nbr E t)).filter fun p => E p.1 p.2).length
def nativeRank (E : Edge) (t : V) := (verts.flatMap fun x => verts.filter fun y =>
  decide (x.val < y.val) && E t x && E t y && E x y).length

private theorem inner (E : Edge) (t x : V) (R : List V) :
    ((((R.filter (E t)).filter (fun y => decide (x<y))).map (fun y => (x,y))).filter
      (fun p => E p.1 p.2)).length =
    (R.filter (fun y => decide (x.val<y.val) && E t y && E x y)).length := by
  induction R with
  | nil => rfl
  | cons y R ih =>
    have cmp : decide (x.val<y.val) = decide (x<y) := rfl
    cases h : decide (x<y) <;> cases p : E t y <;> cases q : E x y <;>
      simp [List.filter_cons,cmp,h,p,q] at ih ⊢ <;>
      first | exact ih | exact congrArg Nat.succ ih | omega

private theorem outer (E : Edge) (t : V) (L R : List V) :
    (((L.filter (E t)).flatMap (fun x =>
      ((R.filter (E t)).filter (fun y => decide (x<y))).map (fun y => (x,y)))).filter
        (fun p => E p.1 p.2)).length =
    (L.flatMap (fun x => R.filter (fun y => decide (x.val<y.val) &&
      E t x && E t y && E x y))).length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases hx : E t x with
    | false =>
      have no : ¬ E t x = true := by simp [hx]
      rw [List.filter_cons_of_neg no,List.flatMap_cons]
      have zero : R.filter (fun y => decide (x.val<y.val) && E t x && E t y && E x y) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y _
        simp [hx]
      rw [zero,List.nil_append]
      exact ih
    | true =>
      simp only [List.filter_cons_of_pos hx,List.flatMap_cons,List.filter_append,
        List.length_append,hx,Bool.and_true]
      rw [inner,ih]

theorem canonicalRankIsNative (E : Edge) (t : V) :
    neighborRank E t = nativeRank E t := outer E t verts verts

end H12TrueFin11TriangleRank

namespace H12Profile1026Rank
abbrev V := Fin 11
abbrev Edge := V → V → Bool
abbrev Signed := Bool × Nat
abbrev CNF := List (List Signed)
def vertices := List.finRange 11
def nbr (E : Edge) (x : V) := vertices.filter (E x)
def pairs (L : List V) := L.flatMap fun i => (L.filter fun j => decide (i<j)).map fun j => (i,j)
def rank (E : Edge) (x : V) :=
  ((pairs (nbr E x)).filter (fun p => E p.1 p.2)).length
def lit (v : Nat → Bool) (l : Signed) := if l.1 then v l.2 else !(v l.2)
def holds (v : Nat → Bool) (cs : CNF) := ∀ c ∈ cs, ∃ l ∈ c, lit v l = true
def oi (x y : V) := x.val * (21-x.val) / 2 + (y.val-x.val)
def eid (x y : V) := if x < y then oi x y else oi y x

/- Actual role rosters in profile (A-only=1, B-only=0, common=2,
   neither=6): 0,1 are the two real anchors; 2 is A-only; 3,4 common. -/
structure Role (E : Edge) : Prop where
  zero : nbr E 0 = [1,2,3,4]
  one : nbr E 1 = [0,3,4]

private theorem ofNbr (E : Edge) (v x : V) : x ∈ nbr E v ↔ E v x = true := by
  simp [nbr,vertices]

theorem actualThreshold (E : Edge) (r : Role E) (gt : rank E 1 < rank E 0) :
    E 2 3 = true ∨ E 2 4 = true := by
  have e13 : E 1 3 = true := (ofNbr E 1 3).mp (by rw [r.one]; decide)
  have e14 : E 1 4 = true := (ofNbr E 1 4).mp (by rw [r.one]; decide)
  have e03 : E 0 3 = true := (ofNbr E 0 3).mp (by rw [r.zero]; decide)
  have e04 : E 0 4 = true := (ofNbr E 0 4).mp (by rw [r.zero]; decide)
  have e12 : E 1 2 = false := by
    cases h : E 1 2 with
    | false => rfl
    | true =>
      have mem := (ofNbr E 1 2).mpr h
      rw [r.one] at mem
      exact False.elim ((by decide : (2:V) ∉ [0,3,4]) mem)
  have p0 : pairs ([1,2,3,4] : List V) = [(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] := by decide
  have p1 : pairs ([0,3,4] : List V) = [(0,3),(0,4),(3,4)] := by decide
  unfold rank at gt
  rw [r.one,r.zero,p1,p0] at gt
  cases h : E 2 3 <;> cases i : E 2 4 <;> cases k : E 3 4 <;>
    simp_all [e12,e13,e14,e03,e04,List.filter]

/- The physical 21,011th through 21,019th clauses, after the Python
   put() de-duplicates and removes tautologies. Not a schematic adder. -/
def thresholdCNF : CNF :=
  [[(true,2072)],[(true,2072),(true,2073)],[(false,2072),(false,20),(true,2073)],
   [(false,2073),(false,2072),(true,20)],[(false,2073),(true,2074)],
   [(false,2072),(false,21),(true,2074)],[(false,2074),(true,2073),(true,2072)],
   [(false,2074),(true,2073),(true,21)],[(true,2074)]]
def extend (base : Nat → Bool) (i : Nat) : Bool :=
  if i = 2072 then true else if i = 2073 then base 20 else
  if i = 2074 then base 20 || base 21 else base i

theorem realRankEmits (E : Edge) (r : Role E) (gt : rank E 1 < rank E 0)
    (base : Nat → Bool)
    (trueEdge : ∀ x y : V, x < y → base (eid x y) = E x y) :
    (∀ i, i ≤ 2071 → extend base i = base i) ∧ holds (extend base) thresholdCNF := by
  have a := trueEdge 2 3 (by decide)
  have b := trueEdge 2 4 (by decide)
  change base 20 = E 2 3 at a
  change base 21 = E 2 4 at b
  have hr := actualThreshold E r gt
  have live : base 20 = true ∨ base 21 = true := by simpa [a,b] using hr
  constructor
  · intro i hi
    have h0 : i ≠ 2072 := by omega
    have h1 : i ≠ 2073 := by omega
    have h2 : i ≠ 2074 := by omega
    simp [extend,h0,h1,h2]
  · cases a0 : base 20 <;> cases b0 : base 21 <;>
      simp_all [holds,thresholdCNF,lit,extend]

end H12Profile1026Rank
namespace H12Profile1026Roles
abbrev V := Fin 11
abbrev Signed := Bool × Nat
abbrev CNF := List (List Signed)
def oi (x y : V) := x.val * (21-x.val)/2 + (y.val-x.val)
def eid (x y : V) := if x<y then oi x y else oi y x
def P (i : Nat) : Signed := (true,i)
def N (i : Nat) : Signed := (false,i)
def roles : CNF :=
  [[P 2],[P 3],[P 4],[N 5],[N 6],[N 7],[N 8],[N 9],[N 10],
   [N 11],[P 12],[P 13],[N 14],[N 15],[N 16],[N 17],[N 18],[N 19]]
def keys : List (V×V) := ([0,1]:List V).flatMap (fun a =>
  ([2,3,4,5,6,7,8,9,10]:List V).map (fun x => (a,x)))
def bit (a x : V) := if a = 0 then ([1,2,3,4]:List V).contains x else
  ([0,3,4]:List V).contains x
def truth (word : Nat → Bool) (l : Signed) := if l.1 then word l.2 else !(word l.2)
def holds (word : Nat → Bool) (F : CNF) := ∀ c ∈ F, ∃ l ∈ c, truth word l = true

theorem realRolesEmit (E : V → V → Bool) (word : Nat → Bool)
    (edges : ∀ x y : V, x ≠ y → word (eid x y) = E x y)
    (h0 : (List.finRange 11).filter (E 0) = [1,2,3,4])
    (h1 : (List.finRange 11).filter (E 1) = [0,3,4]) : holds word roles := by
  have listEq : roles = keys.map (fun t => [(bit t.1 t.2,eid t.1 t.2)]) := by decide
  have keysGood : keys.all (fun t => decide ((t.1 = 0 ∨ t.1 = 1) ∧ t.1 ≠ t.2)) = true := by decide
  have mem (a x : V) : x ∈ (List.finRange 11).filter (E a) ↔ E a x = true := by simp
  have row0 (x : V) : E 0 x = bit 0 x := by
    apply Bool.eq_iff_iff.mpr
    rw [← mem,h0]
    simp [bit]
  have row1 (x : V) : E 1 x = bit 1 x := by
    apply Bool.eq_iff_iff.mpr
    rw [← mem,h1]
    simp [bit]
  intro c hc
  rw [listEq] at hc
  obtain ⟨⟨a,x⟩,hk,rfl⟩ := List.mem_map.mp hc
  have inf := of_decide_eq_true (List.all_eq_true.mp keysGood _ hk)
  have ne : a ≠ x := inf.2
  have actual : E a x = bit a x := by
    rcases inf.1 with eq | eq
    · change a = 0 at eq
      subst a; exact row0 x
    · change a = 1 at eq
      subst a; exact row1 x
  have yes := (edges a x ne).trans actual
  refine ⟨(bit a x,eid a x),by simp,?_⟩
  cases b : bit a x <;> simp_all [truth]

end H12Profile1026Roles

namespace H12Profile1026Emitter
/- Identity between the ORIGINAL sorted combinations and the actual
   Boolean-row predicate, rather than renumbering arbitrary five lists. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rowNormalization (D : List V) (hD : D ∈ keepRows) :
    sideIn (fun x => D.contains x) = D ∧ valid (fun x => D.contains x) := by
  have chk : keepRows.all (fun d => decide
      (sideIn (fun x => d.contains x) = d ∧ valid (fun x => d.contains x))) = true := by
    unfold valid sideIn keepRows comb vs
    decide
  exact of_decide_eq_true (List.all_eq_true.mp chk D hD)

private theorem degreeTrue (word : Nat → Bool) (E : V → V → Bool)
    (edges : ∀ x y : V, x ≠ y → word (eid x y) = E x y)
    (min3 : ∀ x, 3 ≤ degree E x) (x : V) (U : List V)
    (mem : U ∈ comb 8 (vs.filter (fun y => decide (y ≠ x)))) :
    sat word (U.map (fun y => P (eid x y))) := by
  have hsub := (List.mem_sublistsLen.mp (List.mem_reverse.mp mem)).1
  have hlen := (List.mem_sublistsLen.mp (List.mem_reverse.mp mem)).2
  have nd : U.Nodup := hsub.nodup (List.filter_sublist.nodup (List.nodup_finRange 11))
  have cardU : U.toFinset.card = 8 := (List.toFinset_card_of_nodup nd).trans hlen
  let A := (Finset.univ : Finset V).erase x
  let B := A.filter (fun y => E x y = true)
  have cardA : A.card = 10 := by simp [A]
  have cardB : 3 ≤ B.card := min3 x
  have bound : (A \ B).card ≤ 7 := by
    have subBA : B ⊆ A := Finset.filter_subset _ _
    have exactCard : (A \ B).card = A.card - B.card := Finset.card_sdiff_of_subset subBA
    rw [exactCard]
    omega
  by_contra bad
  have sub : U.toFinset ⊆ A \ B := by
    intro y hy
    have yu := List.mem_toFinset.mp hy
    have nx : y ≠ x := by simpa using (List.mem_filter.mp (hsub.subset yu)).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨nx,Finset.mem_univ y⟩,?_⟩
    intro yb
    have yes : E x y = true := (Finset.mem_filter.mp yb).2
    apply bad
    exact ⟨P (eid x y),List.mem_map.mpr ⟨y,yu,rfl⟩,(edges x y (Ne.symm nx)).trans yes⟩
  have le := Finset.card_le_card sub
  omega

theorem baseFromActual (word : Nat → Bool) (E : V → V → Bool)
    (edges : ∀ x y : V, x ≠ y → word (eid x y) = E x y)
    (anchor : E 0 1 = true) (min3 : ∀ x, 3 ≤ degree E x)
    (bad : numeric word) : holds word base := by
  intro c hc
  change c ∈ ([[P 1]] ++ degreeBlock) ++ keeperBlock at hc
  rcases List.mem_append.mp hc with h | hk
  · rcases List.mem_append.mp h with h | h
    · have eq : c = [P 1] := by simpa using h
      subst c
      exact ⟨P 1,by simp,(edges 0 1 (by decide)).trans anchor⟩
    · obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hm
      exact degreeTrue word E edges min3 x U hU
  · obtain ⟨D,hD,hm⟩ := List.mem_flatMap.mp hk
    let d : V → Bool := fun x => D.contains x
    obtain ⟨rep,vd⟩ := rowNormalization D hD
    have ids : ∀ x, gwid d x = wid D x := by
      intro x
      change 56+6*keepRows.idxOf (sideIn (fun y => D.contains y))+
        (outs D).idxOf x = _
      simp only [rep]
      <;> rfl
    rcases List.mem_append.mp hm with blockers | choose
    · obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp blockers
      obtain ⟨⟨y,z⟩,pair,rfl⟩ := List.mem_map.mp hm
      obtain ⟨t,tin,pt⟩ := List.mem_flatMap.mp pair
      obtain ⟨u,ui,pq⟩ := List.mem_map.mp pt
      have ty : t = y := congrArg Prod.fst pq
      have uz : u = z := congrArg Prod.snd pq
      subst t
      subst u
      have dy : d y = true := by simpa [d] using tin
      have dz : d z = true := by simpa [d] using (List.mem_filter.mp ui).1
      have yz : y < z := by simpa using (List.mem_filter.mp ui).2
      have ox := (List.mem_filter.mp hx).2
      change (!(D.contains x)) = true at ox
      have dx : d x = false := by simpa [d] using ox
      simpa only [ids] using bad.2 d vd x dx y z yz dy dz
    · have eq : c = (outs D).map (fun x => P (wid D x)) := by simpa using choose
      subst c
      have sameOut : sideOut d = outs D := rfl
      simpa only [ids,sameOut] using bad.1 d vd


def checkRow (word : Nat → Bool) (c : List Signed) := c.any (truth word)
theorem fresh (w : Nat → Bool) (r j : Nat) (j7 : j<7) :
    extendLex w (aux r j) = before w r (j+1) := by
  have large : ¬2075+7*r+j < 2075 := by omega
  have quo : (2075+7*r+j-2075)/7 = r := by omega
  have rem : (2075+7*r+j-2075)%7 = j := by omega
  simp [extendLex,aux,large,quo,rem]

/- This small bound does not replay the 55-variable order check. Only
   the gap to the first lex auxiliary is needed here. -/
private theorem uidLow (r j : Nat) : u r j < 2075 ∧ v r j < 2075 := by
  have small : ∀ x y : V, eid x y < 2075 := by decide
  exact ⟨small _ _,small _ _⟩
private theorem unswitched (w : Nat → Bool) (r j : Nat) :
    extendLex w (u r j) = w (u r j) ∧ extendLex w (v r j) = w (v r j) := by
  have hh := uidLow r j
  exact ⟨if_pos hh.1,if_pos hh.2⟩

private theorem triples (w : Nat → Bool) (can : canonical w) (r j : Nat)
    (r16 : r<16) (j7 : j<7) :
    (lexTriple r j).all (checkRow (extendLex w)) = true := by
  have step := can r r16 j j7
  obtain ⟨fixU,fixV⟩ := unswitched w r j
  have newZ := fresh w r j j7
  rw [before] at newZ
  cases j with
  | zero =>
    have pre : before w r 0 = true := rfl
    cases a : w (u r 0) <;> cases b : w (v r 0) <;>
      simp_all [lexTriple,checkRow,truth,P,N]
  | succ k =>
    have hk : k < 7 := by omega
    have prev := fresh w r k hk
    cases h : before w r (k+1) <;> cases a : w (u r (k+1)) <;> cases b : w (v r (k+1)) <;>
      simp_all [lexTriple,checkRow,truth,P,N]

theorem incidenceLexEmits (w : Nat → Bool) (can : canonical w) :
    (∀ i, i ≤ 2074 → extendLex w i = w i) ∧ holds (extendLex w) lex := by
  constructor
  · intro i hi
    exact if_pos (by omega)
  · intro c hc
    obtain ⟨r,hr,rmem⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,hj,cm⟩ := List.mem_flatMap.mp rmem
    have good := List.all_eq_true.mp (triples w can r j
      (List.mem_range.mp hr) (List.mem_range.mp hj)) c cm
    exact List.any_eq_true.mp good


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem bankBounds (d : V → Bool) (hd : valid d) (x : V) (hx : d x = false) :
    gwid d x ≤ 2071 := by
  have count : keepRows.length = 336 := by decide
  have drow : sideIn d ∈ keepRows := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_reverse.mpr (List.mem_sublistsLen.mpr ⟨List.filter_sublist,hd.1⟩),?_⟩
    rcases hd.2 with ad | bd
    · have h : (0:V) ∈ sideIn d := by simp [sideIn,vs,ad]
      simp [h]
    · have h : (1:V) ∈ sideIn d := by simp [sideIn,vs,bd]
      simp [h]
  have one := List.idxOf_lt_length_of_mem drow
  rw [count] at one
  have ox : x ∈ sideOut d := by simp [sideOut,vs,hx]
  have two := List.idxOf_lt_length_of_mem ox
  have hsplit := List.length_eq_length_filter_add (l := vs) d
  change vs.length = (sideIn d).length + (sideOut d).length at hsplit
  have len : vs.length = 11 := by simp [vs]
  have card := hd.1
  unfold gwid
  omega

private def concreteSources : Sources where
  bound := bankBounds
  initial := baseFromActual
  rolesTrue := H12Profile1026Roles.realRolesEmit
  rankTrue := fun E w h0 h1 gt edge =>
    H12Profile1026Rank.realRankEmits E ⟨h0,h1⟩ gt w edge
  lexTrue := incidenceLexEmits

/-- No abstract sublemma providers, full-CNF oracle or LRAT assumption.
    Output is a model of THIS explicitly emitted numerical CNF for any
    canonical true graph fitting the four-term profile and its real
    signed bad-keeper valuation. This is reflection, not a SAT replay. -/
theorem completeCanonicalProfile1026 (E : V → V → Bool) (word : Nat → Bool)
    (edges : ∀ x y : V, x ≠ y → word (eid x y) = E x y)
    (anchor : E 0 1 = true) (min3 : ∀ x, 3 ≤ degree E x)
    (h0 : nbr E 0 = [1,2,3,4]) (h1 : nbr E 1 = [0,3,4])
    (unequal : H12TrueFin11TriangleRank.nativeRank E 1 < H12TrueFin11TriangleRank.nativeRank E 0) (canon : canonical word) (bad : numeric word) :
    ∃ out : Nat → Bool, (∀ i, i ≤ 2071 → out i = word i) ∧ holds out full := by
  have real : rank E 1 < rank E 0 := by
    change H12TrueFin11TriangleRank.neighborRank E 1 < H12TrueFin11TriangleRank.neighborRank E 0
    rw [H12TrueFin11TriangleRank.canonicalRankIsNative E 1,H12TrueFin11TriangleRank.canonicalRankIsNative E 0]
    exact unequal
  exact physicalCountermodel1026 concreteSources E word edges anchor min3 h0 h1 real canon bad

#print axioms H12Profile1026Emitter.completeCanonicalProfile1026
end H12Profile1026Emitter
