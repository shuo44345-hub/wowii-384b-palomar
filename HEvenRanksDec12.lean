module

public import HEvenPartitionDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant
variable {n : Nat}

/-- The actual set of all observed triangle counts, with no assumption
about h or about which of the low ranks occur. -/
def values (G : Graph n) : Finset Nat :=
  (distinctValues ((List.finRange n).map G.trianglesAt)).toFinset

theorem sizeValues (G : Graph n) : (values G).card = triangleValueCount G :=
  List.toFinset_card_of_nodup (distinctValues_nodup _)

theorem fromValue (G : Graph n) {r : Nat} (h : r ∈ values G) :
    ∃ x, G.trianglesAt x = r := by
  have seen := (mem_distinctValues r _).mp (List.mem_toFinset.mp h)
  obtain ⟨x,_,e⟩ := List.mem_map.mp seen
  exact ⟨x,e⟩

/-- Select one representative of each required rank, skipping any
specified exceptional ranks as well as ranks zero and one. -/
theorem selectPack (G : Graph n) (m : Nat) (width : 5 ≤ m)
    (loss : Finset Nat) (budget : 2*m + 2 + loss.card ≤ triangleValueCount G)
    (eligible : Fin n → Prop)
    (liftRank : ∀ x, 2 ≤ G.trianglesAt x → G.trianglesAt x ∉ loss →
      ∃ y, eligible y ∧ G.trianglesAt y = G.trianglesAt x) :
    ∃ U, Pack m G U ∧ ∀ y ∈ U, eligible y := by
  classical
  let exclude := insert 0 (insert 1 loss)
  have bound : exclude.card ≤ loss.card + 2 := by
    have a := Finset.card_insert_le 0 (insert 1 loss)
    have b := Finset.card_insert_le 1 loss
    unfold exclude
    omega
  have enough : 2*m ≤ (values G \ exclude).card := by
    have le : (values G).card ≤ (values G \ exclude).card + exclude.card :=
      Finset.card_le_card_sdiff_add_card
    rw [sizeValues] at le
    omega
  obtain ⟨R,sub,count⟩ := Finset.exists_subset_card_eq enough
  have low (r : Nat) (hr : r ∈ R) : 2 ≤ r ∧ r ∉ loss := by
    have no := (Finset.mem_sdiff.mp (sub hr)).2
    simp only [exclude,Finset.mem_insert,not_or] at no
    exact ⟨by omega,no.2.2⟩
  have get (r : Nat) (hr : r ∈ R) : ∃ x, eligible x ∧ G.trianglesAt x = r := by
    obtain ⟨x,e⟩ := fromValue G (Finset.mem_sdiff.mp (sub hr)).1
    obtain ⟨hi,out⟩ := low r hr
    rw [←e] at hi out ⊢
    exact liftRank x hi out
  have number := triangleValueCount_le G
  have pos : 0 < n := by omega
  let rep : Nat → Fin n := fun r => if h : r ∈ R then (get r h).choose else ⟨0,pos⟩
  have real (r : Nat) (hr : r ∈ R) : eligible (rep r) ∧ G.trianglesAt (rep r) = r := by
    simp only [rep,dif_pos hr]
    exact (get r hr).choose_spec
  have mono : Set.InjOn rep (↑R : Set Nat) := by
    intro r hr s hs e
    exact (real r hr).2.symm.trans ((congrArg G.trianglesAt e).trans (real s hs).2)
  refine ⟨R.image rep,⟨width,?_,?_,?_⟩,?_⟩
  · rw [Finset.card_image_of_injOn mono,count]
  · intro x hx y hy eq
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    rw [(real r hr).2,(real s hs).2] at eq
    exact congrArg rep eq
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    rw [(real r hr).2]
    exact (low r hr).1
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    exact (real r hr).1

#print axioms selectPack
end Formal384b.H11Strict.Even
