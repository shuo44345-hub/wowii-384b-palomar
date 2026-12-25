module

public import Formal384b.Definitions

@[expose] public section
namespace Formal384b.K7PhysicalBits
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
def value : List Bool → Nat
  | [] => 0
  | b::l => (if b then 1 else 0) + 2 * value l
def pack (l : List Bool) : Fin 128 := Fin.ofNat 128 (value l)
def checkedBits : Bool := (bitLists 7).all fun p => (List.finRange 7).all fun i =>
  decide ((pack p).val.testBit i.val = bitAt p i.val)
set_option maxRecDepth 3000 in
theorem seven_bit_table : checkedBits=true := by decide +kernel

/-- Every actual neighbor predicate has a true 7-bit realization, in the
same direction as the previously checked row kernel. Applies independently
to both contacts and each of the seven real adjacency rows. -/
theorem actual_seven_mask (f : Fin 7 → Bool) :
    ∃ m : Fin 128, ∀ i : Fin 7, m.val.testBit i.val = f i := by
  obtain ⟨p,hp,matchF⟩ := allContactLists f
  refine ⟨pack p,fun i => ?_⟩
  have c := (List.all_eq_true.mp seven_bit_table) p hp
  have b := of_decide_eq_true ((List.all_eq_true.mp c) i (by simp))
  exact b.trans (matchF i)

theorem actual_nine_masks (A : Fin 7 → Fin 7 → Bool) (c d : Fin 7 → Bool) :
    ∃ rows : Fin 7 → Fin 128, ∃ C D : Fin 128,
      (∀ i j, (rows i).val.testBit j.val=A i j) ∧
      (∀ i, C.val.testBit i.val=c i) ∧ (∀ i, D.val.testBit i.val=d i) := by
  classical
  let rows (i : Fin 7) := Classical.choose (actual_seven_mask (A i))
  obtain ⟨C,hc⟩ := actual_seven_mask c
  obtain ⟨D,hd⟩ := actual_seven_mask d
  exact ⟨rows,C,D,fun i => Classical.choose_spec (actual_seven_mask (A i)),hc,hd⟩
#print axioms seven_bit_table
#print axioms actual_seven_mask
#print axioms actual_nine_masks


def sites : List Nat := [0,1,2,3,4,5,6]
def rowsList (f : Fin 7→Fin 128) : List (Fin 128) := [f 0,f 1,f 2,f 3,f 4,f 5,f 6]
def at7 (i : Nat) : Fin 7 := Fin.ofNat 7 i
theorem val_at7 {i : Nat} (hi : i∈sites) : (at7 i).val=i := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by simpa [sites] using hi
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem get_row {i : Nat} (hi : i∈sites) (f : Fin 7→Fin 128) :
    ((rowsList f)[i]?).getD 0 = f (at7 i) := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by simpa [sites] using hi
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem masks_from_native_G (G : Graph 13) (c d : Fin 13) (site : Fin 7→Fin 13) :
    ∃ A : List (Fin 128), ∃ C D : Fin 128,
      (∀i∈sites,∀j∈sites,G.adj (site (at7 i)) (site (at7 j))=
        ((A[i]?.getD 0).val.testBit j)) ∧
      (∀i∈sites,G.adj c (site (at7 i))=C.val.testBit i) ∧
      (∀i∈sites,G.adj d (site (at7 i))=D.val.testBit i) := by
  obtain ⟨rows,C,D,real,hc,hd⟩ := actual_nine_masks
    (fun i j => G.adj (site i) (site j)) (fun i => G.adj c (site i)) (fun i => G.adj d (site i))
  refine ⟨rowsList rows,C,D,?_,?_,?_⟩
  · intro i hi j hj
    simpa only [get_row hi rows,val_at7 hj] using (real (at7 i) (at7 j)).symm
  · intro i hi
    simpa only [val_at7 hi] using (hc (at7 i)).symm
  · intro i hi
    simpa only [val_at7 hi] using (hd (at7 i)).symm
#print axioms masks_from_native_G
end Formal384b.K7PhysicalBits
