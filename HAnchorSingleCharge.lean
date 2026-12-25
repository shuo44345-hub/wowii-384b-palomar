module

public import HAnchorSingleSpecial
public import HAnchorCollision

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

include D

theorem aCharge (J : Nodes n) (sub : J ⊆ B) (k : Nat) (three : 3 ≤ k+1)
    (h : ∀ z ∈ J, z ∉ D.X → G.trianglesAt z ≤ k+1) :
    J.card + 1 ≤ k + D.X.card := by
  have dis : a ∉ J \ D.X := fun hit => D.cut.toRule.out D.aa (sub (Finset.mem_sdiff.mp hit).1)
  have high : insert a (J \ D.X) ⊆ actualHigh G := Finset.insert_subset
    (D.toSolo.aHigh D.aa) (Finset.Subset.trans Finset.sdiff_subset (sub.trans D.toSolo.bHigh))
  have count := D.toSolo.cap _ k high (by
    intro z hz
    rcases Finset.mem_insert.mp hz with e|m
    · subst z; exact D.aRank.trans three
    exact h _ (Finset.mem_sdiff.mp m).1 (Finset.mem_sdiff.mp m).2)
  rw [Finset.card_insert_of_notMem dis] at count
  have i : (J ∩ D.X).card ≤ D.X.card := Finset.card_le_card Finset.inter_subset_right
  have j := Finset.card_sdiff_add_card_inter J D.X
  omega

/-- An anchored row containing three independent leaves can be
    charged conservatively as three blockers. The fragile vertex
    already occupies one of the two slots at ranks 2,3. -/
theorem leafCharge (clear : a ∉ D.E) (V : Nodes n) (sub : V ⊆ D.W)
    (ind : ∀ x ∈ V, ∀ y ∈ V, G.adj x y ≠ true)
    (y : Fin n) (yb : y ∈ B) (adj : ∀ x ∈ V, G.adj y x = true) :
    2 * V.card.choose 2 ≤ 5 + 3 * D.X.card := by
  have la := sub.trans D.wa
  have both : Double G A B V := fun x hx w hw ne =>
    D.pairBlocks (sub hx) (sub hw) ne (ind _ hx _ hw) yb (adj _ hx) (adj _ hw)
  let Z := crowd G A B V
  have zb : Z ⊆ B := fun _ h => (Finset.mem_filter.mp h).1
  have reg (z) (hz : z ∈ Z) (out : z ∉ D.X) : Thin G A z := by
    apply D.toSolo.thinB _ (zb hz) out
    intro v h
    rw [D.frag,Finset.mem_singleton] at h
    subst v
    intro az
    have low := D.sparseCtr clear ((D.centers z).mpr ⟨zb hz,az⟩) sub
    have high : 2 ≤ degreeOn G V z := (Finset.mem_filter.mp hz).2.2
    omega
  have size := D.aCharge Z zb 4 (by decide) (fun z h out =>
    (crowdRanks la ind _ h (reg z h out)).1)
  have triples := D.aCharge (Z.filter (fun i => degreeOn G V i = 3))
    (Finset.Subset.trans (Finset.filter_subset _ _) zb) 2 (by decide) (by
      intro z hz out
      obtain ⟨h,full⟩ := Finset.mem_filter.mp hz
      exact (crowdRanks la ind _ h (reg z h out)).2 full)
  have many := both.charge la
  unfold Z at size triples
  omega

#print axioms leafCharge

end Frame
end Formal384b.Anchored.SingleA
