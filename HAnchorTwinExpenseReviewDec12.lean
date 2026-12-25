module

public import HAnchorTwinSmallDec12
public import HAnchorTwinAlertPayDec12

@[expose] public section
namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

theorem activeW (ww : w ∈ F.W) (ok : ¬ F.Alert w) (pos : 1 ≤ degreeOn G B w) :
    G.trianglesAt w ≤ F.M := by
  obtain ⟨wb,wx,wa,wc,_,_⟩ := F.wInfo ww
  have thin : Thin G F.R w := by
    apply (S.b_pool w wb wx (S.quiet F.left.zero w wb wx)).restrict
    intro x h wx'
    have xw : G.adj x w = true := (G.symm _ _).trans wx'
    refine Finset.mem_sdiff.mpr ⟨h,fun hit => ?_⟩
    rcases Finset.mem_union.mp hit with xp | xq
    · exact F.noIntruder (w:=w) ⟨F.wLeft ww,wa,pos,x,xp,xw⟩
    · exact ok (F.activeAlert ⟨F.wRight ww,wc,pos,x,xq,xw⟩)
  have bound := thin.bound
  have pay := F.rSparse
  have size := F.rSize
  have min := F.minM
  omega

theorem anchoredIso (live : 0 < S.X.card) (ww : w ∈ F.W) (iso : degreeOn G B w = 0)
    (H O : Nodes n) (pair : H.card = 2) (other : O.card = 2)
    (oa : O ⊆ A \ S.L) (side : H ∪ O = F.left.R ∪ F.right.R)
    (miss : ∀ x ∈ O, G.adj x w ≠ true) : G.trianglesAt w ≤ F.M := by
  let N := nbr G A w
  let D := ((({p,q} : Nodes n) \ S.L) ∪ H) ∪ (S.E \ (F.left.R ∪ F.right.R))
  have sub : N ⊆ (A \ S.L) \ O := by
    intro x h
    have xw := (G.symm _ _).trans (Finset.mem_filter.mp h).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1,?_⟩,
      fun xo => miss x xo xw⟩
    exact fun xl => (F.wInfo ww).2.1 (S.light xl (F.wB ww) xw)
  have sz := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset oa,Finset.card_sdiff_of_subset S.la,S.aSize,other] at sz
  have rank : G.trianglesAt w = edgeCount G N := by unfold N; rw [trueRank,F.isoA ww iso]
  have cap := F.anchorCap
  have xle := S.x_le_l
  have bound := F.lOne
  have k := Finset.card_le_card F.restAnchor
  have ex : D.card ≤ 3 + F.rest.card := by
    have pp : S.L ⊆ ({p,q} : Nodes n) := Finset.filter_subset _ _
    have le := Finset.card_union_le (({p,q} : Nodes n) \ S.L) H
    rw [Finset.card_sdiff_of_subset pp,pair,show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at le
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (by omega) F.uncovered)
  have few : D.card ≤ 4 := by omega
  have thin (x : Fin n) (xn : x ∈ N) (xd : x ∉ D) : degreeOn G N x ≤ 1 := by
    obtain ⟨h,xo⟩ := Finset.mem_sdiff.mp (sub xn)
    obtain ⟨xa,xl⟩ := Finset.mem_sdiff.mp h
    have out : x ∉ F.left.R ∪ F.right.R := by
      rw [← side]
      exact fun h => (Finset.mem_union.mp h).elim
        (fun xh => xd (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr xh))))) xo
    have xp : x ∉ ({p,q} : Nodes n) := fun e => xd (Finset.mem_union.mpr
      (.inl (Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨e,xl⟩)))))
    have xe : x ∉ S.E := fun e => xd (Finset.mem_union.mpr
      (.inr (Finset.mem_sdiff.mpr ⟨e,out⟩)))
    exact (S.a_thin x xa xp xe).internal
      (S.cut.apart.mono (show N ⊆ A from Finset.filter_subset _ _) (Finset.Subset.refl _))
  have min := F.minM
  have width := S.width
  by_contra bad
  obtain ⟨four,all,_⟩ := denseCenters G N D few thin (by omega)
  have ge := Finset.card_le_card all
  have le := sparseFour G N D (by omega) few thin
  have none := F.five (by omega)
  omega

theorem expensive (ww : w ∈ F.W) (ok : ¬ F.Alert w) (hi : F.M < G.trianglesAt w) :
    S.X.card = 0 ∧ G.trianglesAt v ≤ F.M ∧ (¬ ∃ z, F.Alert z) ∧
    (∀ z ∈ F.W, z ≠ w → G.trianglesAt z ≤ F.M) := by
  have iso : degreeOn G B w = 0 := by
    by_contra h
    exact (Nat.not_lt.mpr (F.activeW ww ok (by omega))) hi
  have miss := F.outside ww ok
  have x0 : S.X.card = 0 := by
    by_contra nz
    refine Nat.not_lt.mpr ?_ hi
    rcases miss with ma|mc
    · exact F.anchoredIso (by omega) ww iso F.right.R F.left.R F.right.rSize
        F.left.rSize F.lSub (Finset.union_comm _ _) ma
    · exact F.anchoredIso (by omega) ww iso F.left.R F.right.R F.left.rSize
        F.right.rSize F.rSub rfl mc
  have cap : 2*m-6 ≤ F.M := by
    have d := F.deltaLe
    unfold M
    omega
  have upper := (F.richRight x0 ww iso miss (by omega)).2
  have width := S.width
  obtain ⟨low,cl,next⟩ := F.smallIso (by omega) x0 w ww iso miss (by omega)
  have none : ¬ ∃ z, F.Alert z := by
    rintro ⟨z,hit⟩
    obtain ⟨x,xq⟩ := Finset.card_pos.mp (show 0 < F.right.R.card by rw [F.right.rSize];decide)
    obtain ⟨y,yq,yx⟩ := F.right.other x xq
    exact (hit.2.2 x xq).2.1 y yq (cl x xq y yq yx.symm)
  refine ⟨x0,low.trans cap,none,?_⟩
  intro z zw ne
  have clean : ¬ F.Alert z := fun h => none ⟨z,h⟩
  by_cases h : degreeOn G B z = 0
  · exact (next z zw ne h (F.outside zw clean)).trans cap
  · exact F.activeW zw clean (by omega)

end BlueDuo
#print axioms BlueDuo.anchoredIso
#print axioms BlueDuo.expensive
end Formal384b.Anchored
