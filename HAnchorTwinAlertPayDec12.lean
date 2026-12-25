module

public import HAnchorTwinEndgameDec12
public import HAnchorTwinFiveReviewDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BlueDuo
variable (F : BlueDuo S a c u v)

include F

theorem alertPay (hit : F.Alert w) (y : Fin n) (yr : y ∈ F.right.R) :
    G.trianglesAt y ≤ F.M := by
  obtain ⟨wv,wc,all⟩ := hit
  obtain ⟨free,no,row⟩ := all y yr
  have yw : G.adj y w = true :=
    (Finset.mem_filter.mp (show w ∈ nbr G B y by rw [row];simp)).2
  have upper := F.right.thirdBound w wv wc y yr free no row
  have wd := S.width
  have xcap := F.anchorCap
  have dcap := F.deltaLe
  have score : F.M = 2*m - 4 - S.X.card - F.delta := rfl
  by_contra high
  have fitting : m = 6 ∧ S.X.card = 1 ∧ F.rest.card = 0 ∧ 5 + bit G v w < G.trianglesAt y ∧
      (∀ x ∈ F.left.R, G.adj v x = true → G.adj w x ≠ true) := by
    by_cases vw : G.adj v w = true
    · obtain ⟨vx,wa,wu⟩ := F.incidentFree wv wc yr yw vw
      have one : F.delta ≤ 1 := by
        by_contra many
        exact (F.twoMates (by omega)).2.1 vx
      have empty := F.spareEmpty vx (by
        intro i ir
        obtain ⟨out,_,nb⟩ := all i ir
        exact ⟨out,(Finset.mem_filter.mp (show v ∈ nbr G B i by rw [nb];simp)).2⟩)
      rw [bitBy _ _ _ vw] at upper ⊢
      refine ⟨by omega,by omega,empty,by omega,?_⟩
      intro x xp _ wx
      exact F.noTouchP (F.right.vb wv) (F.right.vx wv) wa wu
        (Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨F.right.gb,(G.symm _ _).trans vw⟩⟩) xp wx
    rw [bitOff _ _ _ vw] at upper ⊢
    obtain ⟨_,vx,uv⟩ := F.twoMates (by omega)
    refine ⟨by omega,by omega,F.five (by omega),by omega,?_⟩
    intro x xp vx' _
    exact F.noTouchP F.right.gb vx F.av.symm uv.symm
      (Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨F.right.fb,(G.symm _ _).trans F.right.fg⟩⟩)
      xp vx'
  obtain ⟨six,one,empty,full,forbid⟩ := fitting
  obtain ⟨size,complete,vAll,wAll⟩ := F.right.thirdExact w wv wc y yr free no row full
  apply F.noFullR six one empty yr size complete
  intro x hx
  obtain ⟨xa,yx⟩ := Finset.mem_filter.mp hx
  have xl : x ∉ S.L := fun h => F.right.vx wv
    (S.light h (F.right.vb wv) ((G.symm _ _).trans (wAll x hx)))
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨xa,xl⟩,?_⟩
  intro p
  rcases Finset.mem_union.mp p with l|r
  · exact forbid x l (vAll x hx) (wAll x hx)
  exact no x r yx

#print axioms alertPay

end BlueDuo
end Formal384b.Anchored
