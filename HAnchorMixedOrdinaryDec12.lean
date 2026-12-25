module

public import HAnchorMixedPoolDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem seesP {b a} (bv : b ∈ D.V) (aa : a ∈ A) (ba : G.adj b a = true) : a ∈ D.P := by
  have ab := (G.symm _ _).trans ba
  obtain ⟨h,o⟩ := Finset.mem_sdiff.mp bv
  obtain ⟨bb,bx⟩ := Finset.mem_sdiff.mp h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
    ⟨fun e => o (Finset.mem_filter.mpr ⟨bb,e ▸ ab⟩),aa⟩,fun l => bx (D.toSolo.light l bb ab)⟩

theorem yV : y ∈ D.V :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨D.yB,D.yOut⟩,
    fun h => D.miss (Finset.mem_filter.mp h).2⟩

theorem rP : D.R ⊆ D.P :=
  fun _ h => D.seesP D.yV (D.rA h) (Finset.mem_filter.mp h).2

theorem isolateA {a} (au : a ∈ D.U) (iso : ¬ 1 ≤ degreeOn G A a) :
    G.trianglesAt a ≤ m - 1 := by
  rw [trueRank]
  refine (edgeMono G ?_).trans D.jBudget
  intro b h
  have ab := (Finset.mem_filter.mp h).2
  have high := D.toSolo.highOnly (D.toSolo.aHigh (D.Usub au))
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp au).1).2 b ab
  rw [←D.cut.cover] at high
  have bb : b ∈ B := (Finset.mem_union.mp high).resolve_left fun ba =>
    iso (Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨ba,ab⟩⟩)
  exact Finset.mem_sdiff.mpr ⟨bb,fun bt => D.unexposed au bt ((G.symm _ _).trans ab)⟩

theorem isolateB {b} (bv : b ∈ D.V) (iso : ¬ 1 ≤ degreeOn G B b) :
    G.trianglesAt b ≤ m - D.toSolo.L.card + 2 := by
  rw [trueRank]
  refine (edgeMono G ?_).trans D.pBudget
  intro a h
  have ba := (Finset.mem_filter.mp h).2
  have high := D.toSolo.highOnly (D.toSolo.bHigh (D.Vsub bv)) (D.toSolo.bOff (D.Vsub bv)) a ba
  rw [←D.cut.cover] at high
  have aa : a ∈ A := (Finset.mem_union.mp high).resolve_right fun ab =>
    iso (Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ab,ba⟩⟩)
  exact D.seesP bv aa ba

theorem mateA (uu : u ∈ D.U) : G.trianglesAt u ≤ m + 1 := by
  have missJ : x ∉ D.J := fun h => D.cut.toRule.out D.xA (D.jB h)
  rw [(D.uThinJ uu).split missJ ((G.symm _ _).trans D.xu)]
  have edge := (edgeMono G (show nbr G D.J u ⊆ D.J from Finset.filter_subset _ _)).trans D.jBudget
  have pay := degreeMono G ((show nbr G D.J u ⊆ D.J from Finset.filter_subset _ _).trans D.jB) x
  have size : degreeOn G B x = 2 := D.kSize
  have m6 := D.width
  omega

theorem missK {a} (au : a ∈ D.U) (out : a ∉ D.IA) (ax : a ≠ x) (an' : a ≠ u)
    (act : 1 ≤ degreeOn G A a) {b} (bk : b ∈ D.K) : G.adj b a ≠ true :=
  fun e => out (Finset.mem_filter.mpr ⟨au,ax,an',act,b,bk,e⟩)

theorem plainA {a} (au : a ∈ D.U) (out : a ∉ D.IA) (ax : a ≠ x) (an' : a ≠ u)
    (act : 1 ≤ degreeOn G A a) : G.trianglesAt a ≤ 2*m - 7 := by
  let N := B \ insert y D.K
  have nb : N ⊆ B := Finset.sdiff_subset
  have ns : N.card + 3 = m := by
    have sub := Finset.insert_subset D.yB D.kB
    have no : y ∉ D.K := (Finset.mem_sdiff.mp D.yV).2
    have pay := Finset.card_sdiff_add_card_eq_card sub
    rw [Finset.card_insert_of_notMem no,D.kSize,D.toSolo.bSize] at pay
    exact pay
  have m6 := D.width
  have cap := SingleA.Frame.smallPool G N D.toSolo.X 1 (by omega)
    (D.toSolo.x_le_l.trans D.toSolo.lightBound) (by
      intro b bn bn'
      have bk : b ∉ D.K := fun h => (Finset.mem_sdiff.mp bn).2 (Finset.mem_insert.mpr (Or.inr h))
      have bv : b ∈ D.V := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨nb bn,bn'⟩,bk⟩
      exact (D.vThin bv).internal (D.cut.apart.symm.mono_left nb))
  have thin : Thin G N a := by
    apply (D.uThin au).restrict
    intro b bb ab
    have ba := (G.symm _ _).trans ab
    refine Finset.mem_sdiff.mpr ⟨bb,?_⟩
    intro h
    rcases Finset.mem_insert.mp h with eq | bk
    · subst b; exact D.unexposed au D.yT ba
    exact D.missK au out ax an' act bk ba
  have low := thin.bound
  omega

theorem plainB {b} (bv : b ∈ D.V) (out : b ∉ D.IB) (byy : b ≠ y) (bz : b ≠ z)
    (act : 1 ≤ degreeOn G B b) : G.trianglesAt b ≤ 2*m - 5 := by
  let N := D.P \ D.R
  have np : N ⊆ D.P := Finset.sdiff_subset
  have size : N.card + D.toSolo.L.card + 2 = m := by
    have pay := Finset.card_sdiff_add_card_eq_card D.rP
    have pp := D.pSize
    rw [D.rSize] at pay
    unfold N
    omega
  let F := (({p,q} : Nodes n) \ D.toSolo.L) ∪ (D.toSolo.E \ D.R)
  have lc := D.toSolo.lightBound
  have wide := D.width
  have fc : F.card ≤ 2 := by
    have cost := Finset.card_union_le (({p,q} : Nodes n) \ D.toSolo.L) (D.toSolo.E \ D.R)
    have parts := D.rootSize
    have fe := D.eSmall
    have pin := D.sBound
    unfold F
    omega
  have cap := SingleA.Frame.smallPool G N F 2 (by omega) fc (by
    intro a an' no
    apply D.nThin np a an'
    intro ah
    rcases Finset.mem_union.mp ah with r | e
    · exact no (Finset.mem_union.mpr (Or.inl r))
    exact no (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨e,(Finset.mem_sdiff.mp an').2⟩))))
  have thin : Thin G N b := by
    apply (D.vThinP bv).restrict
    intro a ap ba
    exact Finset.mem_sdiff.mpr ⟨ap,fun ar => out (Finset.mem_filter.mpr
      ⟨bv,byy,bz,act,a,ar,(G.symm _ _).trans ba⟩)⟩
  have low := thin.bound
  omega

theorem ordinaryA {a} (au : a ∈ D.U) (out : a ∉ D.IA) : G.trianglesAt a ≤ D.M := by
  have m6 := D.width
  unfold M
  by_cases hx : a = x
  · subst a; have h := D.xLo; omega
  by_cases hu : a = u
  · subst a; have h := D.mateA au; omega
  by_cases act : 1 ≤ degreeOn G A a
  · have h := D.plainA au out hx hu act; omega
  have h := D.isolateA au act
  omega

theorem ordinaryB {b} (bv : b ∈ D.V) (out : b ∉ D.IB) (bz : b ≠ z)
    (iso : m - D.toSolo.L.card + 2 ≤ D.M) : G.trianglesAt b ≤ D.M := by
  have m6 := D.width
  by_cases eq : b = y
  · subst b; have h := D.yLo; unfold M; omega
  by_cases act : 1 ≤ degreeOn G B b
  · have h := D.plainB bv out eq bz act; unfold M; omega
  exact (D.isolateB bv act).trans iso

#print axioms ordinaryA
#print axioms ordinaryB
end Frame
end Formal384b.Anchored.Mixed
