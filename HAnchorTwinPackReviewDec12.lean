module

public import HAnchorTwinExpenseReviewDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

theorem tightLow (z : Fin n) (zk : z ∈ F.rest) : G.trianglesAt z ≤ m := by
  have zb := S.tb ((Finset.mem_sdiff.mp zk).1)
  obtain ⟨x,xl,only⟩ := S.witness (F.restAnchor zk)
  have xa := S.la xl
  have xz := (Finset.mem_filter.mp (show z ∈ nbr G B x by rw [only]; simp)).2
  have zx : G.adj z x = true := (G.symm _ _).trans xz
  let N := insert x (nbr G B z)
  have narrow : Thin G N z := by
    have force (v : Fin n) (zv : G.adj z v = true) (vo : v ∉ N) :
        v ∈ (nbr G A z).erase x := by
      have hi := S.highOnly (S.bHigh zb) (S.bOff zb) v zv
      rw [← S.cut.cover] at hi
      have va : v ∈ A := (Finset.mem_union.mp hi).resolve_right
        (fun vb => vo (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨vb,zv⟩))))
      exact Finset.mem_erase.mpr ⟨fun e => vo (Finset.mem_insert.mpr (Or.inl e)),
        Finset.mem_filter.mpr ⟨va,zv⟩⟩
    have card := Finset.card_erase_of_mem (show x ∈ nbr G A z from Finset.mem_filter.mpr ⟨xa,zx⟩)
    rw [show (nbr G A z).card = 2 from (Finset.mem_filter.mp ((Finset.mem_sdiff.mp zk).1)).2] at card
    intro v w zv zw vo wo
    exact Finset.card_le_one.mp card.le v (force v zv vo) w (force w zw wo)
  have independent (v : Fin n) (vn : v ∈ nbr G B z) (w : Fin n) (wn : w ∈ N)
      (vw : G.adj v w = true) : False := by
    obtain ⟨vb,zv⟩ := Finset.mem_filter.mp vn
    rcases Finset.mem_insert.mp wn with e | wh
    · subst w
      have hit : v ∈ nbr G B x := Finset.mem_filter.mpr ⟨vb,(G.symm _ _).trans vw⟩
      rw [only,Finset.mem_singleton] at hit
      exact edgeNe G zv hit.symm
    have out : v ∉ S.X := fun h => edgeNe G zv (Finset.card_le_one.mp F.anchorCap z (F.restAnchor zk) v h)
    have eq := S.quiet F.left.zero v vb out z w ((G.symm _ _).trans zv) vw (S.cut.toRule.swap.out zb)
      (S.cut.toRule.swap.out (Finset.mem_filter.mp wh).1)
    exact edgeNe G (Finset.mem_filter.mp wh).2 eq
  have no := independentEdges G N (by
    intro v vn w wn vw
    rcases Finset.mem_insert.mp vn with e | hv
    · rcases Finset.mem_insert.mp wn with e' | hw
      · subst v; subst w; simp [G.loopless] at vw
      · exact independent w hw v vn ((G.symm _ _).trans vw)
    · exact independent v hv w wn vw)
  have pay := narrow.bound
  have sub : nbr G B z ⊆ B.erase z := by
    intro y h
    obtain ⟨yb,zy⟩ := Finset.mem_filter.mp h
    exact Finset.mem_erase.mpr ⟨(edgeNe G zy).symm,yb⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem zb,S.bSize] at cap
  have ins : N.card ≤ (nbr G B z).card + 1 := Finset.card_insert_le _ _
  have m6 := S.width
  omega


noncomputable def Z : Nodes n := ((B \ S.X) \ F.mates) ∪ F.rest

theorem zSub : F.Z ⊆ B :=
  Finset.union_subset (Finset.sdiff_subset.trans Finset.sdiff_subset)
    (F.restAnchor.trans S.xb)

theorem zSize : F.Z.card + S.X.card + F.delta = m + F.rest.card := by
  have dis : Disjoint ((B \ S.X) \ F.mates) F.rest := by
    apply Finset.disjoint_left.mpr
    intro x h r
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (F.restAnchor r)
  have sub : F.mates ⊆ B \ S.X := fun _ h =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (F.mateSub h)).1,(Finset.mem_sdiff.mp h).2⟩
  have d := Finset.card_sdiff_add_card_eq_card sub
  have e := Finset.card_sdiff_add_card_eq_card S.xb
  rw [S.bSize] at e
  unfold Z delta
  rw [Finset.card_union_of_disjoint dis]
  omega

theorem notInZ (x0 : S.X.card = 0) : v ∉ F.Z := by
  have vx : v ∉ S.X := by rw [Finset.card_eq_zero.mp x0]; simp
  intro h
  rcases Finset.mem_union.mp h with hv|hv
  · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mpr ⟨by simp,vx⟩)
  exact vx (F.restAnchor hv)

theorem hW (h : w ∈ F.Z) (hi : F.M < G.trianglesAt w) : w ∈ F.W := by
  rcases Finset.mem_union.mp h with hb|hk
  · obtain ⟨bw,out⟩ := Finset.mem_sdiff.mp hb
    have min := F.minM
    have width := S.width
    have wa : w ≠ a := by intro e;subst w;have := F.top;omega
    have wc : w ≠ c := by intro e;subst w;have := F.bot;omega
    have wo : w ∉ ({u,v} : Nodes n) := fun e =>
      out (Finset.mem_sdiff.mpr ⟨e,(Finset.mem_sdiff.mp bw).2⟩)
    exact Finset.mem_sdiff.mpr ⟨bw,by simpa [wa,wc] using wo⟩
  have le := F.tightLow w hk
  have pos := Finset.card_pos.mpr ⟨w,hk⟩
  have no := F.five (by omega)
  omega

theorem alertPack (hit : F.Alert w) :
    ∃ Y ⊆ A, m ≤ Y.card + F.rest.card + 3 ∧ ∀ x ∈ Y, G.trianglesAt x ≤ F.M := by
  have dis : Disjoint S.unexposed F.right.R := by
    apply Finset.disjoint_left.mpr
    intro x xu xr
    exact (Finset.mem_sdiff.mp xu).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp xu).1,c,F.right.ft,(Finset.mem_filter.mp xr).2⟩)
  refine ⟨S.unexposed ∪ F.right.R, Finset.union_subset S.unexposedA F.right.ra,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,F.right.rSize]
    have := F.unMin
    omega
  intro x hx
  exact (Finset.mem_union.mp hx).elim (F.cheap x) (F.alertPay hit x)

end BlueDuo
#print axioms BlueDuo.tightLow
#print axioms BlueDuo.hW
#print axioms BlueDuo.alertPack
end Formal384b.Anchored
