module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace H12WitnessIDs

abbrev V := Fin 11
abbrev Side := V → Bool
def vs := List.finRange 11
def ins (d : Side) := vs.filter d
def outs (d : Side) := vs.filter (fun x => !(d x))
def valid (d : Side) := (ins d).length = 5 ∧ (d 0 = true ∨ d 1 = true)
def rows : List (List V) := ((List.sublistsLen 5 vs).reverse).filter
  (fun xs => xs.contains 0 || xs.contains 1)
def gate (d : Side) (x : V) : Nat :=
  56 + 6 * rows.idxOf (ins d) + (outs d).idxOf x

/- Reverse of mathlib sublistsLen has the include-first order of Python's
   itertools.combinations, not the library's opposite default. -/
theorem combinationsRec (k : Nat) (a : V) (l : List V) :
    (List.sublistsLen (k+1) (a::l)).reverse =
    ((List.sublistsLen k l).reverse.map (List.cons a)) ++
    (List.sublistsLen (k+1) l).reverse := by
  rw [List.sublistsLen_succ_cons,List.reverse_append,List.map_reverse]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem rowCount : rows.length = 336 := by decide

theorem insideMem (d : Side) (x : V) : x ∈ ins d ↔ d x = true := by
  simp [ins,vs]
theorem outsideMem (d : Side) (x : V) : x ∈ outs d ↔ d x = false := by
  simp [outs,vs]
theorem isRow {d : Side} (h : valid d) : ins d ∈ rows := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_reverse.mpr (List.mem_sublistsLen.mpr ⟨List.filter_sublist,h.1⟩),?_⟩
  rcases h.2 with h | h
  · have mem := (insideMem d 0).mpr h
    simp [mem]
  · have mem := (insideMem d 1).mpr h
    simp [mem]

theorem outsideSix {d : Side} (h : valid d) : (outs d).length = 6 := by
  have q := List.length_eq_length_filter_add (l := vs) d
  have len : vs.length = 11 := by simp [vs]
  change vs.length = (ins d).length + (outs d).length at q
  have := h.1
  omega

theorem gateBounds {d : Side} (h : valid d) {x : V} (hx : d x = false) :
    56 ≤ gate d x ∧ gate d x ≤ 2071 := by
  have row := List.idxOf_lt_length_of_mem (isRow h)
  have col := List.idxOf_lt_length_of_mem ((outsideMem d x).mpr hx)
  rw [rowCount] at row
  rw [outsideSix h] at col
  unfold gate
  omega

theorem gateInjective {d e : Side} {x y : V} (hd : valid d) (he : valid e)
    (hx : d x = false) (hy : e y = false) (same : gate d x = gate e y) :
    d = e ∧ x = y := by
  have dx := List.idxOf_lt_length_of_mem ((outsideMem d x).mpr hx)
  have ey := List.idxOf_lt_length_of_mem ((outsideMem e y).mpr hy)
  rw [outsideSix hd] at dx
  rw [outsideSix he] at ey
  unfold gate at same
  have rr : rows.idxOf (ins d) = rows.idxOf (ins e) := by omega
  have eqIn := (List.idxOf_inj (isRow hd)).mp rr
  have eqSide : d = e := by
    funext i
    have iff : d i = true ↔ e i = true := (insideMem d i).symm.trans
      (eqIn ▸ (insideMem e i))
    cases dh : d i <;> cases eh : e i <;> simp_all
  subst e
  have cc : (outs d).idxOf x = (outs d).idxOf y := by omega
  exact ⟨rfl,(List.idxOf_inj ((outsideMem d x).mpr hx)).mp cc⟩

/-- All role-consistent semantic bits fit in one numerical valuation,
    not an independently chosen bit for each occurrence of a literal.
    Variables 1--55 (and 0) keep the delivered graph word unchanged. -/
theorem extendWord (edges : Nat → Bool) (w : Side → V → Bool) :
    ∃ v : Nat → Bool, (∀ i, i ≤ 55 → v i = edges i) ∧
      (∀ d, valid d → ∀ x, d x = false → v (gate d x) = w d x) := by
  classical
  let v : Nat → Bool := fun i => if i ≤ 55 then edges i else
    decide (∃ d : Side, valid d ∧ ∃ x : V, d x = false ∧ gate d x = i ∧ w d x = true)
  refine ⟨v,fun i h => by simp [v,h],?_⟩
  intro d hd x hx
  have lower := (gateBounds hd hx).1
  have nlow : ¬ gate d x ≤ 55 := by omega
  cases val : w d x with
  | true =>
    have yes : ∃ e : Side, valid e ∧ ∃ y : V, e y = false ∧
        gate e y = gate d x ∧ w e y = true := ⟨d,hd,x,hx,rfl,val⟩
    simp [v,nlow,yes]
  | false =>
    have no : ¬ ∃ e : Side, valid e ∧ ∃ y : V, e y = false ∧
        gate e y = gate d x ∧ w e y = true := by
      rintro ⟨e,he,y,hy,same,wt⟩
      obtain ⟨rfl,rfl⟩ := gateInjective he hd hy hx same
      simp_all
    simp [v,nlow,no]

#print axioms H12WitnessIDs.combinationsRec
#print axioms H12WitnessIDs.rowCount
#print axioms H12WitnessIDs.gateInjective
#print axioms H12WitnessIDs.extendWord
end H12WitnessIDs
