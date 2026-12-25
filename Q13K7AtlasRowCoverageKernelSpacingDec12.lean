module

public import Std

@[expose] public section

/-! Atlas-free coverage. The checker for finite catalog rows only needs
to supply every one-vertex extension of previously certified representatives.
The induction does not assume a canonical labeling or an isomorphism oracle. -/
namespace Formal384b.K7AtlasCover
universe u
abbrev Rel (a : Type u) := a → a → Bool
structure Iso {a b : Type u} (A : Rel a) (B : Rel b) where
  to : a → b
  inv : b → a
  left : ∀ x, inv (to x) = x
  right : ∀ x, to (inv x) = x
  adj : ∀ x y, A x y = B (to x) (to y)

def Iso.trans {A : Rel a} {B : Rel b} {C : Rel c} (p : Iso A B) (q : Iso B C) :
    Iso A C where
  to x := q.to (p.to x)
  inv y := p.inv (q.inv y)
  left x := by simp only [q.left, p.left]
  right x := by simp only [p.right, q.right]
  adj x y := (p.adj x y).trans (q.adj _ _)
def extend (B : Rel a) (contact : a → Bool) : Rel (Option a)
  | none, none => false
  | some x, none => contact x
  | none, some y => contact y
  | some x, some y => B x y
def strip (A : Rel (Option a)) : Rel a := fun x y => A (some x) (some y)

def transportedExtension (A : Rel (Option a)) (B : Rel b) (p : Iso (strip A) B)
    (sym : ∀ x y, A x y = A y x) (loop : A none none = false) :
    Iso A (extend B (fun y => A none (some (p.inv y)))) where
  to := Option.map p.to
  inv := Option.map p.inv
  left x := by cases x <;> simp [Option.map, p.left]
  right x := by cases x <;> simp [Option.map, p.right]
  adj x y := by
    cases x with
    | none =>
      cases y with
      | none => exact loop
      | some v => simp [Option.map, extend, p.left]
    | some u =>
      cases y with
      | none => simpa [Option.map, extend, p.left] using sym (some u) none
      | some v => exact p.adj u v

theorem covers_next {a : Type} (prev : List (Rel a)) (next : List (Rel (Option a)))
    (allPrev : ∀ A : Rel a, (∀ x y, A x y=A y x) → (∀ x, A x x=false) →
      ∃ B ∈ prev, Nonempty (Iso A B))
    (allExtensions : ∀ B ∈ prev, ∀ contact : a → Bool,
      ∃ C ∈ next, Nonempty (Iso (extend B contact) C))
    (A : Rel (Option a)) (sym : ∀ x y, A x y=A y x) (loop : ∀ x, A x x=false) :
    ∃ C ∈ next, Nonempty (Iso A C) := by
  obtain ⟨B,hB,⟨p⟩⟩ := allPrev (strip A) (fun x y => sym (some x) (some y))
    (fun x => loop (some x))
  obtain ⟨C,hC,⟨q⟩⟩ := allExtensions B hB (fun y => A none (some (p.inv y)))
  exact ⟨C,hC,⟨(transportedExtension A B p sym (loop none)).trans q⟩⟩

def fromFin : Fin (n+1) → Option (Fin n) := Fin.cases none some
def toFin : Option (Fin n) → Fin (n+1)
  | none => 0
  | some x => x.succ

def finIsOption (A : Rel (Fin (n+1))) : Iso A (fun u v => A (toFin u) (toFin v)) where
  to := fromFin
  inv := toFin
  left x := Fin.cases (motive := fun z => toFin (fromFin z)=z) rfl (fun _ => rfl) x
  right x := by cases x <;> rfl
  adj x y := by
    have h (z : Fin (n+1)) : toFin (fromFin z)=z :=
      Fin.cases (motive := fun w => toFin (fromFin w)=w) rfl (fun _ => rfl) z
    simp only [h]


/-- The final stage may throw away precisely the rows whose edge count or
minimum degree fails the original filter. Only conjugacy-invariance of that
concrete filter is needed; omitted catalog entries cannot establish it. -/
theorem covers_selected_next {a : Type} (prev : List (Rel a))
    (next : List (Rel (Option a))) (eligible : Rel (Option a) → Prop)
    (conjugate : ∀ {A B}, Iso A B → eligible A → eligible B)
    (allPrev : ∀ A : Rel a, (∀ x y, A x y=A y x) → (∀ x, A x x=false) →
      ∃ B ∈ prev, Nonempty (Iso A B))
    (allExtensions : ∀ B ∈ prev, ∀ contact : a → Bool, eligible (extend B contact) →
      ∃ C ∈ next, Nonempty (Iso (extend B contact) C))
    (A : Rel (Option a)) (sym : ∀ x y, A x y=A y x) (loop : ∀ x, A x x=false)
    (hA : eligible A) : ∃ C ∈ next, Nonempty (Iso A C) := by
  obtain ⟨B,hB,⟨p⟩⟩ := allPrev (strip A) (fun x y => sym (some x) (some y))
    (fun x => loop (some x))
  let q := transportedExtension A B p sym (loop none)
  obtain ⟨C,hC,⟨r⟩⟩ := allExtensions B hB (fun y => A none (some (p.inv y))) (conjugate q hA)
  exact ⟨C,hC,⟨q.trans r⟩⟩
#print axioms covers_selected_next

#print axioms covers_next
#print axioms finIsOption


/-- Every decoded permutation is *checked* in both directions. Completeness
of a permutation ranking algorithm is not needed: bad indices simply fail. -/
def permMap (p : List Nat) (x : Fin (n+1)) : Fin (n+1) :=
  Fin.ofNat (n+1) (p[x.val]?.getD 0)
def invMap (p : List Nat) (x : Fin (n+1)) : Fin (n+1) :=
  Fin.ofNat (n+1) (p.idxOf x.val)
def mapOK (A B : Rel (Fin (n+1))) (p : List Nat) : Bool :=
  (List.finRange (n+1)).all fun x =>
    decide (invMap p (permMap p x) = x) &&
    decide (permMap p (invMap p x) = x) &&
    (List.finRange (n+1)).all (fun y => decide (A x y = B (permMap p x) (permMap p y)))

def isoOfMapOK (A B : Rel (Fin (n+1))) (p : List Nat)
    (h : mapOK A B p = true) : Iso A B := by
  have atX (x : Fin (n+1)) := (List.all_eq_true.mp h) x (by simp)
  refine {to := permMap p, inv := invMap p, left := ?_, right := ?_, adj := ?_}
  · intro x
    have hx := atX x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hx.1.1
  · intro x
    have hx := atX x
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    exact hx.1.2
  · intro x y
    have hx := atX x
    simp only [Bool.and_eq_true] at hx
    exact of_decide_eq_true ((List.all_eq_true.mp hx.2) y (by simp))

def fact : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fact n
def unrank : Nat → List Nat → Nat → List Nat
 | 0, _, _ => []
 | n+1, available, idx =>
   let pos := idx / fact n
   let y := available[pos]?.getD 0
   y :: unrank n (available.erase y) (idx % fact n)
def lexPerm (n i : Nat) : List Nat := unrank n (List.range n) i

def key (n i j : Nat) := i*(2*n-i-1)/2 + (j-i-1)
def rawEdge (n m i j : Nat) : Bool :=
  if i < j then m.testBit (key n i j)
  else if j < i then m.testBit (key n j i) else false
def maskRel (n m : Nat) : Rel (Fin n) := fun i j => rawEdge n m i.val j.val
def appended (n old contact : Nat) : Rel (Fin (n+1)) := fun i j =>
  if i.val=n then (j.val != n && contact.testBit j.val)
  else if j.val=n then contact.testBit i.val else rawEdge n old i.val j.val
/-- A nontrivial final-stage map is checked directly below. -/
theorem sampleFinalMap : mapOK (maskRel 7 2057776) (appended 6 31 63) (lexPerm 7 872) = true := by decide +kernel
def sampleFinalIso : Iso (maskRel 7 2057776) (appended 6 31 63) :=
  isoOfMapOK _ _ _ sampleFinalMap
#print axioms isoOfMapOK
#print axioms sampleFinalIso


def Iso.symm {A : Rel a} {B : Rel b} (p : Iso A B) : Iso B A where
  to := p.inv
  inv := p.to
  left := p.right
  right := p.left
  adj x y := by simpa only [p.right] using (p.adj (p.inv x) (p.inv y)).symm

def bitLists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitLists n).flatMap fun tail => [false::tail,true::tail]
def bitAt (p : List Bool) (i : Nat) := (p[i]?).getD false

theorem allContactLists (f : Fin n → Bool) :
    ∃ p ∈ bitLists n, ∀ i : Fin n, bitAt p i.val = f i := by
  induction n with
  | zero => exact ⟨[],by simp [bitLists],fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨l,hl,atL⟩ := ih (fun i => f i.succ)
    refine ⟨f 0 :: l,List.mem_flatMap.mpr ⟨l,hl,?_⟩,?_⟩
    · cases h : f 0 <;> simp
    · intro i
      refine Fin.cases (motive := fun j => bitAt (f 0 :: l) j.val = f j) rfl (fun j => ?_) i
      simpa [bitAt] using atL j

def extensionBits (n old : Nat) (contact : List Bool) : Rel (Fin (n+1)) := fun i j =>
  if i.val=n then (j.val != n && bitAt contact j.val)
  else if j.val=n then bitAt contact i.val else rawEdge n old i.val j.val
def passes (n : Nat) (G : Rel (Fin (n+1))) : Bool :=
  if n != 6 then true else
    let vs := List.finRange (n+1)
    let e := (vs.map fun i => (vs.filter (fun j => decide (i.val < j.val) && G i j)).length).sum
    decide (11 ≤ e) && decide (e ≤ 13) &&
      vs.all (fun i => decide (2 ≤ (vs.filter (G i)).length))
def entryOK (n old : Nat) (contact : List Bool) (targets : List Nat) (code : Nat) : Bool :=
  let G := extensionBits n old contact
  if code=0 then !(passes n G) else
    let id := (code-1) / fact (n+1)
    let m := targets[id]?.getD 0
    decide (m ∈ targets) && mapOK (maskRel (n+1) m) G (lexPerm (n+1) ((code-1) % fact (n+1)))
def rowOK (n old : Nat) (targets codes : List Nat) : Bool :=
  (bitLists n).all fun p => entryOK n old p targets (codes[(bitLists n).idxOf p]?.getD 0)

theorem mapped_if_passes (n old : Nat) (p : List Bool) (targets : List Nat) (code : Nat)
    (v : passes n (extensionBits n old p)=true) (ok : entryOK n old p targets code=true) :
    ∃ t ∈ targets, Nonempty (Iso (extensionBits n old p) (maskRel (n+1) t)) := by
  by_cases zero : code=0
  · simp [entryOK,zero,v] at ok
  · simp only [entryOK,zero,if_false,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨_,ok.1,⟨(isoOfMapOK _ _ _ ok.2).symm⟩⟩
theorem mapped_row (n old : Nat) (targets codes : List Nat) (ok : rowOK n old targets codes=true)
    (p : List Bool) (hp : p ∈ bitLists n) (v : passes n (extensionBits n old p)=true) :
    ∃ t ∈ targets, Nonempty (Iso (extensionBits n old p) (maskRel (n+1) t)) :=
  mapped_if_passes n old p targets _ v ((List.all_eq_true.mp ok) p hp)
#print axioms allContactLists
#print axioms mapped_row
end Formal384b.K7AtlasCover
