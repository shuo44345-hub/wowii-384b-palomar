module

public import HAnchorMixedMateBaseDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

/-- At most four potential high guards at z force a full four-clique
    and both mixed triangles through y whenever its charge exceeds seven. -/
theorem tightMateY (small : m = 6) (zv : z ∈ D.V) (uu : u ∈ D.U)
    (pin : 1 ≤ D.toSolo.L.card) (over : D.M < G.trianglesAt z) : G.trianglesAt y = 3 := by
  let N := nbr G A z
  have up : u ∈ D.P := by
    have un := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp uu).1).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(edgeNe G D.xu).symm,D.uA⟩,
      fun l => un (Finset.mem_filter.mp l).1⟩
  have inc : N ⊆ D.P.erase u := by
    intro a an'
    refine Finset.mem_erase.mpr ⟨?_,D.npSub zv an'⟩
    intro e
    subst a
    exact D.mateNoZU zv uu (Finset.mem_filter.mp an').2
  have size : N.card ≤ 4 := by
    have lim := Finset.card_le_card inc
    rw [Finset.card_erase_of_mem up] at lim
    have cost := D.pSize
    omega
  have budget := edgeBound G N
  have mx := Nat.mul_le_mul size (show N.card-1 ≤ 3 by omega)
  have pay := (D.vThin zv).split (D.cut.toRule.swap.out D.yB) ((G.symm _ _).trans D.yz)
  change G.trianglesAt z = edgeCount G N + degreeOn G N y at pay
  have ny := degreeMono G (show N ⊆ A from Finset.filter_subset _ _) y
  have dy : degreeOn G A y = 2 := D.rSize
  unfold M at over
  have full : N.card * (N.card-1) ≤ 2 * edgeCount G N := by omega
  have both : degreeOn G N y = 2 := by omega
  have same : nbr G N y = D.R := by
    apply Finset.eq_of_subset_of_card_le
    · intro a h
      obtain ⟨an',ya⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp an').1,ya⟩
    · change D.R.card ≤ degreeOn G N y
      rw [D.rSize,both]
  have rn : D.R ⊆ N := by rw [←same]; exact Finset.filter_subset _ _
  have hit : nbr G D.R z = D.R := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    exact fun a ar => Finset.mem_filter.mpr ⟨ar,(Finset.mem_filter.mp (rn ar)).2⟩
  have pair : 1 ≤ edgeCount G D.R := by
    obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp D.rSize
    have ar : a ∈ D.R := by rw [eq]; simp
    have br : b ∈ D.R := by rw [eq]; simp
    have e := completeOfFull G N full a (rn ar) b (rn br) ab
    have pos : 1 ≤ degreeOn G D.R a := Finset.card_pos.mpr
      ⟨b,Finset.mem_filter.mpr ⟨br,e⟩⟩
    rw [edgeErase G ar]
    omega
  have yr := (D.vThin D.yV).split (D.cut.toRule.swap.out D.zB) D.yz
  change G.trianglesAt y = edgeCount G D.R + (nbr G D.R z).card at yr
  rw [hit,D.rSize] at yr
  have low := D.yLo
  omega

/-- The tight anchor and isolated mate block three of the six B sites.
    All remaining sites are compulsory contacts for the high vertex u. -/
theorem tightMatePool (small : m = 6) (zv : z ∈ D.V) (uu : u ∈ D.U)
    (all : D.toSolo.X ⊆ D.toSolo.T) (hit : ∃ b ∈ D.toSolo.X, b ∉ D.K) :
    ∃ b ∈ D.V, b ∉ D.K ∧ nbr G B u = insert b D.K := by
  obtain ⟨r,rx,rk⟩ := hit
  have win := Finset.card_pos.mpr ⟨r,Finset.mem_inter.mpr ⟨all rx,rx⟩⟩
  have lim := D.sBound.trans D.toSolo.lightBound
  have zj : z ∈ D.J := Finset.mem_sdiff.mpr ⟨D.zB,fun zt =>
    (D.tCase zt).elim (edgeNe G D.yz).symm (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp zv).1).2⟩
  have three : (D.J.erase z).card = 3 := by
    rw [Finset.card_erase_of_mem zj]
    have count := D.jSize
    omega
  have inc : nbr G B u ⊆ D.J.erase z := by
    intro b h
    obtain ⟨bb,ub⟩ := Finset.mem_filter.mp h
    have bu := (G.symm _ _).trans ub
    exact Finset.mem_erase.mpr ⟨fun e => D.mateNoZU zv uu (e ▸ bu),
      Finset.mem_sdiff.mpr ⟨bb,fun bt => D.unexposed uu bt bu⟩⟩
  have eq : nbr G B u = D.J.erase z := by
    have count := D.toSolo.total (D.toSolo.aHigh D.uA)
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp uu).1).2
    have internal := (D.uThin uu).internal D.cut.apart
    have high := D.mateDegree D.uA (edgeNe G D.xu).symm
    exact Finset.eq_of_subset_of_card_le inc (show (D.J.erase z).card ≤ degreeOn G B u by omega)
  have keep : D.K ⊆ D.J.erase z := by
    intro a ak
    have ay : a ≠ y := fun e => (Finset.mem_sdiff.mp D.yV).2 (e ▸ ak)
    have ax : a ∉ D.toSolo.X := by
      intro h
      have e := Finset.card_le_one.mp (D.toSolo.x_le_l.trans D.toSolo.lightBound) a h r rx
      exact rk (e ▸ ak)
    have off : a ≠ z := fun e => (Finset.mem_sdiff.mp zv).2 (e ▸ ak)
    exact Finset.mem_erase.mpr ⟨off,Finset.mem_sdiff.mpr ⟨D.kB ak,fun at' =>
      (D.tCase at').elim ay ax⟩⟩
  have smallSet := Finset.card_sdiff_add_card_eq_card keep
  rw [D.kSize,three] at smallSet
  obtain ⟨b,bh⟩ := Finset.card_pos.mp (show 0 < ((D.J.erase z) \ D.K).card by omega)
  obtain ⟨bin,bk⟩ := Finset.mem_sdiff.mp bh
  have bj := (Finset.mem_erase.mp bin).2
  have bv : b ∈ D.V := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨D.jB bj,
    fun h => (Finset.mem_sdiff.mp bj).2 (all h)⟩,bk⟩
  refine ⟨b,bv,bk,?_⟩
  rw [eq]
  symm
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset bin keep)
    (by rw [Finset.card_insert_of_notMem bk,D.kSize,three])

theorem mateTightSix (small : m = 6) (zv : z ∈ D.V) (uu : u ∈ D.U)
    (all : D.toSolo.X ⊆ D.toSolo.T) (hit : ∃ b ∈ D.toSolo.X, b ∉ D.K) :
    G.trianglesAt z ≤ D.M := by
  by_contra no
  obtain ⟨b,bv,bk,eq⟩ := D.tightMatePool small zv uu all hit
  obtain ⟨r,rx,_⟩ := hit
  have pin := (Finset.card_pos.mpr ⟨r,rx⟩).trans_le D.toSolo.x_le_l
  have top := D.tightMateY small zv uu pin (Nat.lt_of_not_le no)
  have diff : G.trianglesAt x ≠ G.trianglesAt y := fun e => D.cut.toRule.out D.xA
    ((D.C.unique (D.toSolo.aHigh D.xA) (D.toSolo.bHigh D.yB) e).symm ▸ D.yB)
  have kin : D.K ⊆ nbr G B u := by rw [eq]; exact Finset.subset_insert _ _
  have see : nbr G D.K u = D.K :=
    Finset.Subset.antisymm (Finset.filter_subset _ _)
      (fun _ h => Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp (kin h)).2⟩)
  have xt : Thin G B x := by
    rw [thinOff]
    have pay := degreeOff G B x
    have dx := (D.toSolo.rankA x D.xFrag).2.2.1
    have k : degreeOn G B x = 2 := D.kSize
    omega
  have tx := xt.split (D.cut.toRule.out D.uA) D.xu
  change G.trianglesAt x = edgeCount G D.K + (nbr G D.K u).card at tx
  rw [see,D.kSize] at tx
  have xl := D.xLo
  have zero : edgeCount G D.K = 0 := by omega
  have pay := (D.uThin uu).split (D.cut.toRule.out D.xA) ((G.symm _ _).trans D.xu)
  have two := degreeMono G (show nbr G B u ⊆ B from Finset.filter_subset _ _) x
  have cap : degreeOn G B x = 2 := D.kSize
  have one := (D.vThin bv).internal (D.cut.apart.symm.mono_left D.kB)
  have lo := D.mateFourA D.uA (edgeNe G D.xu).symm
  have e : edgeCount G (nbr G B u) ≤ 1 := by rw [eq,edgeInsert G _ _ bk,zero]; omega
  omega

#print axioms tightMateY
#print axioms tightMatePool
#print axioms mateTightSix
end Frame
end Formal384b.Anchored.Mixed
