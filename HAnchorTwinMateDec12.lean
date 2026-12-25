module

public import HAnchorTwinQuietDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

/-- If c's B-mate misses an A-contact, that contact needs another A-contact for support. -/
theorem pairRight {i j} (ir : i ∈ F.right.R) (jr : j ∈ F.right.R) (ij : i ≠ j)
    (miss : G.adj i v ≠ true) : G.adj i j = true := by
  obtain ⟨r,ri,rc⟩ := S.C.paid i c (F.right.seen ir)
  have hi := S.highOnly (S.bHigh F.right.fb) (S.bOff F.right.fb) r rc
  rw [← S.cut.cover] at hi
  rcases Finset.mem_union.mp hi with ra | rb
  · have rr : r ∈ F.right.R := Finset.mem_filter.mpr ⟨ra,rc⟩
    have eq := F.right.peer ir jr ij.symm rr (edgeNe G ri).symm
    subst r
    exact ri
  · have hit : r ∈ nbr G B c := Finset.mem_filter.mpr ⟨rb,rc⟩
    rw [F.right.mate,Finset.mem_singleton] at hit
    subst r
    exact False.elim (miss ri)

theorem lowMate (empty : S.X.card = 0) (i : Fin n) (ir : i ∈ F.right.R)
    (iv : G.adj i v ≠ true) : G.trianglesAt v ≤ 2*m-6 ∧
      ∀ x∈F.right.R, ∀ y∈F.right.R, x ≠ y → G.adj x y = true := by
  have thin := F.unanchoredThin empty F.right.gb
  have vu : v ≠ u := by
    intro eq
    subst v
    exact F.ac (thin a c ((G.symm _ _).trans F.left.fg) ((G.symm _ _).trans F.right.fg)
      (S.cut.toRule.swap.out F.left.fb) (S.cut.toRule.swap.out F.right.fb))
  have reason : v ∈ F.left.V :=
    Finset.mem_erase.mpr ⟨vu,Finset.mem_sdiff.mpr ⟨F.right.gb,
      by rw [Finset.card_eq_zero.mp empty]; simp⟩⟩
  have pos : 1 ≤ degreeOn G B v := Finset.card_pos.mpr
    ⟨c,Finset.mem_filter.mpr ⟨F.right.fb,(G.symm _ _).trans F.right.fg⟩⟩
  obtain ⟨j,jr,ji⟩ := F.right.other i ir
  let N := nbr G A v
  have peer (x : Fin n) (xn : x ∈ N) (xr : x ∈ F.right.R) : x = j := by
    apply F.right.peer ir jr ji xr
    intro e; subst x
    exact iv ((G.symm _ _).trans (Finset.mem_filter.mp xn).2)
  have sub : N ⊆ insert j F.R := by
    intro x xn
    obtain ⟨xa,vx⟩ := Finset.mem_filter.mp xn
    by_cases xr : x ∈ F.right.R
    · exact Finset.mem_insert.mpr (Or.inl (peer x xn xr))
    have xl : x ∉ F.left.R := fun h =>
      F.noIntruder (w:=v) ⟨reason,F.av.symm,pos,x,h,(G.symm _ _).trans vx⟩
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨xa,by rw [Finset.card_eq_zero.mp (F.noLight empty)]; simp⟩,
        fun h => (Finset.mem_union.mp h).elim xl xr⟩))
  have one : degreeOn G N c ≤ 1 := by
    have hit : nbr G N c ⊆ {j} := by
      intro x h
      obtain ⟨xn,cx⟩ := Finset.mem_filter.mp h
      exact Finset.mem_singleton.mpr
        (peer x xn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp xn).1,cx⟩))
    exact (Finset.card_le_card hit).trans (by simp)
  have cap := edgeMono G sub
  have out : j ∉ F.R := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr jr))
  rw [edgeInsert G F.R j out] at cap
  have le : degreeOn G F.R j ≤ F.R.card := Finset.card_filter_le _ _
  have rank : G.trianglesAt v = edgeCount G N + degreeOn G N c :=
    thin.split (S.cut.toRule.swap.out F.right.fb) ((G.symm _ _).trans F.right.fg)
  have size := F.rSize
  have sparse := F.rSparse
  refine ⟨by omega,?_⟩
  intro x xr y yr xy
  by_cases xi : x = i
  · subst x; exact F.pairRight ir yr xy iv
  have eq := F.right.peer xr ir (Ne.symm xi) yr xy.symm
  subst y
  exact (G.symm _ _).trans (F.pairRight ir xr (Ne.symm xi) iv)

end BlueDuo
#print axioms BlueDuo.pairRight
#print axioms BlueDuo.lowMate
end Formal384b.Anchored
