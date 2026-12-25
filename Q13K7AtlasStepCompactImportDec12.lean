module

public import Q13K7AtlasRowCoverageKernelSpacingDec12

@[expose] public section
namespace Formal384b.K7AtlasCover
/-- The last coordinate, not the first, is the appended vertex in the
certificates. These two maps connect the abstract Option induction to the
literal numbered data, without presuming a permutation supplied externally. -/
def splitLast (x : Fin (n+1)) : Option (Fin n) :=
  if h : x.val < n then some ⟨x.val,h⟩ else none
def joinLast : Option (Fin n) → Fin (n+1)
  | none => Fin.last n
  | some x => ⟨x.val, by omega⟩
theorem leftLast (x : Fin (n+1)) : joinLast (splitLast x)=x := by
  unfold splitLast
  split
  · exact Fin.ext rfl
  · apply Fin.ext
    change n = x.val
    omega
theorem rightLast (x : Option (Fin n)) : splitLast (joinLast x)=x := by
  cases x with
  | none => simp [splitLast,joinLast]
  | some a => simp [splitLast,joinLast,a.isLt]
def originalAsOption (A : Rel (Fin (n+1))) :
    Iso A (fun x y => A (joinLast x) (joinLast y)) where
  to := splitLast
  inv := joinLast
  left := leftLast
  right := rightLast
  adj x y := by simp only [leftLast]

def bitsAsExtension (old : Nat) (contact : Fin n → Bool) (p : List Bool)
    (hp : ∀ x : Fin n, bitAt p x.val = contact x) :
    Iso (extend (maskRel n old) contact) (extensionBits n old p) where
  to := joinLast
  inv := splitLast
  left := rightLast
  right := leftLast
  adj x y := by
    cases x with
    | none =>
      cases y with
      | none => simp [extend,extensionBits,joinLast]
      | some v => simp [extend,extensionBits,joinLast,Nat.ne_of_lt v.isLt,hp v]
    | some u =>
      have hu := Nat.ne_of_lt u.isLt
      cases y with
      | none => simp [extend,extensionBits,joinLast,hu,hp u]
      | some v => simp [extend,extensionBits,joinLast,hu,Nat.ne_of_lt v.isLt,maskRel]
/-- The only remaining mathematical assumptions for this table induction
are the previous stage and invariance of the concrete final-stage filter.
A universal contact function is physically matched, not a presumed mask. -/
theorem from_checked_rows (n : Nat) (prev targets : List Nat)
    (prevOK : ∀ A : Rel (Fin n), (∀ x y, A x y = A y x) → (∀ x, A x x = false) →
      ∃ m ∈ prev, Nonempty (Iso A (maskRel n m)))
    (rows : ∀ m ∈ prev, ∃ codes, rowOK n m targets codes=true)
    (invPass : ∀ (A B : Rel (Fin (n+1))), (∀ x y, A x y=A y x) →
      (∀ x, A x x=false) → Iso A B → passes n A=true → passes n B=true)
    (G : Rel (Fin (n+1))) (sym : ∀ x y, G x y=G y x) (loop : ∀ x, G x x=false)
    (fg : passes n G=true) :
    ∃ m ∈ targets, Nonempty (Iso G (maskRel (n+1) m)) := by
  let AO : Rel (Option (Fin n)) := fun x y => G (joinLast x) (joinLast y)
  obtain ⟨old,ho,⟨q⟩⟩ := prevOK (strip AO) (fun x y => sym _ _) (fun x => loop _)
  let contact : Fin n → Bool := fun y => AO none (some (q.inv y))
  obtain ⟨p,hp,repr⟩ := allContactLists contact
  let iso := ((originalAsOption G).trans (transportedExtension AO _ q
    (fun x y => sym _ _) (loop _))).trans (bitsAsExtension old contact p repr)
  obtain ⟨codes,hcodes⟩ := rows old ho
  obtain ⟨m,hm,⟨r⟩⟩ := mapped_row n old targets codes hcodes p hp (invPass _ _ sym loop iso fg)
  exact ⟨m,hm,⟨iso.trans r⟩⟩
#print axioms from_checked_rows
end Formal384b.K7AtlasCover
