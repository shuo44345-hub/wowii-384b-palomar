module

public import HAnchorThinDec12
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Formal384b.Anchored
open H11Strict H11Rank
variable {n : Nat} {G : Graph n} {A B L : Nodes n}

def blocks (G : Graph n) (A B : Nodes n) (x y : Fin n) : Nodes n :=
  B.filter (fun z => degreeOn G A z = 3 ∧ G.adj z x = true ∧ G.adj z y = true)

def crowd (G : Graph n) (A B L : Nodes n) : Nodes n :=
  B.filter (fun z => degreeOn G A z = 3 ∧ 2 ≤ degreeOn G L z)

def Double (G : Graph n) (A B L : Nodes n) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 2 ≤ (blocks G A B x y).card

theorem Double.lower (both : Double G A B L) :
    2 * L.card.choose 2 ≤ ∑ z ∈ crowd G A B L, (degreeOn G L z).choose 2 := by
  let Z := crowd G A B L
  let W := L.powersetCard 2
  have pay (P : Nodes n) (hp : P ∈ W) : 2 ≤ (Z.filter (fun z => P ⊆ nbr G L z)).card := by
    obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp size
    have xl : x ∈ L := sub (by simp)
    have yl : y ∈ L := sub (by simp)
    refine (both x xl y yl ne).trans (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨zb,deg,zx,zy⟩ := Finset.mem_filter.mp hz
    have m : ({x,y} : Nodes n) ⊆ nbr G L z :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨xl,zx⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨yl,zy⟩))
    have b : 2 ≤ degreeOn G L z := size ▸ Finset.card_le_card m
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨zb,deg,b⟩,m⟩
  have eq (z : Fin n) :
      (W.filter (fun P => P ⊆ nbr G L z)).card = (degreeOn G L z).choose 2 := by
    have same : W.filter (fun P => P ⊆ nbr G L z) = (nbr G L z).powersetCard 2 := by
      ext P
      rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h =>
        ⟨⟨Finset.Subset.trans h.1 (Finset.filter_subset _ _),h.2⟩,h.1⟩⟩
    rw [same,Finset.card_powersetCard]
    rfl
  calc
    _ = ∑ _ ∈ W, (2 : Nat) := by simp [W,Nat.mul_comm]
    _ ≤ ∑ P ∈ W, (Z.filter (fun z => P ⊆ nbr G L z)).card := Finset.sum_le_sum pay
    _ = ∑ z ∈ Z, (W.filter (fun P => P ⊆ nbr G L z)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun z _ => eq z)

/-- Count each blocker once, and twice more if it sees three leaves. -/
theorem Double.charge (both : Double G A B L) (la : L ⊆ A) :
    2 * L.card.choose 2 ≤ (crowd G A B L).card +
      2 * ((crowd G A B L).filter (fun z => degreeOn G L z = 3)).card := by
  let Z := crowd G A B L
  refine both.lower.trans ?_
  calc
    _ ≤ ∑ z ∈ Z, (1 + 2 * (if degreeOn G L z = 3 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨_,cross,many⟩ := Finset.mem_filter.mp hz
      have lim := degreeMono G la z
      rcases show degreeOn G L z = 2 ∨ degreeOn G L z = 3 by omega with two|three
      · rw [two]; decide
      · rw [three]; decide
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.card_filter]
      simp [Z]

#print axioms Formal384b.Anchored.Double.charge
end Formal384b.Anchored
