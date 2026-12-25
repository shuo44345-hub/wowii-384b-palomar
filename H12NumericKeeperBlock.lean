module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace H12NumericKeeperBlock
abbrev V := Fin 11
abbrev Side := V → Bool
abbrev Edge := V → V → Bool
def inside (d : Side) := (List.finRange 11).filter d
def outside (d : Side) := (List.finRange 11).filter (fun x => !(d x))
def candidate (d : Side) := (inside d).length = 5 ∧ (d 0 = true ∨ d 1 = true)
def roster := ((List.sublistsLen 5 (List.finRange 11)).reverse).filter
  (fun xs => xs.contains 0 || xs.contains 1)
def wid (d : Side) (x : V) := 56 + 6 * roster.idxOf (inside d) + (outside d).idxOf x
def oi (x y : V) : Nat := x.val * (21-x.val) / 2 + (y.val-x.val)
def eid (x y : V) := if x < y then oi x y else oi y x
def decoded (v : Nat → Bool) (x y : V) :=
  if x < y then v (oi x y) else if y < x then v (oi y x) else false
def badRows (E : Edge) (w : Side → V → Bool) :=
  (∀ d, candidate d → ∃ x, d x = false ∧ w d x = true) ∧
  (∀ d, candidate d → ∀ x, d x = false → w d x = true →
    ∀ y z : V, y < z → d y = true → d z = true →
      ¬ (E x y = true ∧ E x z = true))

/- True/false sign is positive/negative respectively; the two fields
   give exactly the sign and the 1-based variable printed in DIMACS. -/
abbrev Signed := Bool × Nat
def literal (v : Nat → Bool) (l : Signed) : Bool :=
  if l.1 then v l.2 else !(v l.2)
def sat (v : Nat → Bool) (C : List Signed) := ∃ l ∈ C, literal v l = true
def chooseClause (d : Side) := (outside d).map (fun x => (true,wid d x))
def rejectClause (d : Side) (x y z : V) : List Signed :=
  [(false,wid d x),(false,eid x y),(false,eid x z)]

/- The 336 positive rows and their 20160 negatively-guarded clauses.
   Site labels and the occurrence order within each clause are concrete. -/
def numericRows (v : Nat → Bool) :=
  (∀ d, candidate d → sat v (chooseClause d)) ∧
  (∀ d, candidate d → ∀ x, d x = false →
    ∀ y z : V, y < z → d y = true → d z = true → sat v (rejectClause d x y z))

private theorem posSat (v : Nat → Bool) (d : Side) :
    sat v (chooseClause d) ↔ ∃ x, d x = false ∧ v (wid d x) = true := by
  constructor
  · rintro ⟨_,hm,yes⟩
    obtain ⟨x,ox,rfl⟩ := List.mem_map.mp hm
    exact ⟨x,by simpa [outside] using ox,yes⟩
  · rintro ⟨x,ox,yes⟩
    refine ⟨(true,wid d x),List.mem_map.mpr ⟨x,?_,rfl⟩,yes⟩
    simpa [outside] using ox

private theorem negSat (v : Nat → Bool) (w a b : Nat) :
    sat v [(false,w),(false,a),(false,b)] ↔
      (v w = true → ¬ (v a = true ∧ v b = true)) := by
  cases W : v w <;> cases A : v a <;> cases B : v b <;>
    simp [sat,literal,W,A,B]

private theorem trueAddress (v : Nat → Bool) (x y : V) (ne : x ≠ y) :
    v (eid x y) = decoded v x y := by
  by_cases xy : x < y
  · simp [eid,decoded,xy]
  · have yx : y < x := lt_of_le_of_ne (le_of_not_gt xy) (Ne.symm ne)
    simp [eid,decoded,xy,yx]

private theorem blockSat (v : Nat → Bool) (d : Side) (x y z : V)
    (out : d x = false) (hy : d y = true) (hz : d z = true) :
    sat v (rejectClause d x y z) ↔
      (v (wid d x) = true → ¬ (decoded v x y = true ∧ decoded v x z = true)) := by
  have xy : x ≠ y := fun eq => by subst y; simp_all
  have xz : x ≠ z := fun eq => by subst z; simp_all
  have h := negSat v (wid d x) (eid x y) (eid x z)
  rw [trueAddress v x y xy,trueAddress v x z xz] at h
  exact h

theorem actualRowsIff (v : Nat → Bool) :
    numericRows v ↔ badRows (decoded v) (fun d x => v (wid d x)) := by
  constructor
  · rintro ⟨choose,blocks⟩
    refine ⟨fun d hd => (posSat v d).mp (choose d hd),?_⟩
    intro d hd x hx selected y z yz dy dz
    exact (blockSat v d x y z hx dy dz).mp (blocks d hd x hx y z yz dy dz) selected
  · rintro ⟨choose,blocks⟩
    refine ⟨fun d hd => (posSat v d).mpr (choose d hd),?_⟩
    intro d hd x hx y z yz dy dz
    apply (blockSat v d x y z hx dy dz).mpr
    intro selected
    exact blocks d hd x hx selected y z yz dy dz

#print axioms H12NumericKeeperBlock.actualRowsIff
end H12NumericKeeperBlock
