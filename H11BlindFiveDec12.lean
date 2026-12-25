module

public import H11FourUnpaidDec12
public import H11SixCliqueDec12
public import H11TrueLinkDec12

@[expose] public section

/-! A paid five-clique with a blind member. No path/cycle classification
is needed: two neighbors of x already determine which two residual
points must be isolated if the first keeper choice fails. -/
namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n} {F : Physical G}

def paid (F : Physical G) := F.U \ unpaid F

theorem paidIn (F : Physical G) : paid F ⊆ F.U := Finset.sdiff_subset

theorem paidIff (F : Physical G) (x : Fin n) (xu : x ∈ F.U) :
    x ∈ paid F ↔ G.adj x F.s = true := by
  constructor
  · exact fun hp => paidOut F x xu (Finset.mem_sdiff.mp hp).2
  · exact fun e => Finset.mem_sdiff.mpr ⟨xu,fun h => (Finset.mem_filter.mp h).2 e⟩

structure BlindFive (F : Physical G) where
  p : Fin n
  pi : p ∈ paid F
  five : (paid F).card = 5
  blind : ∀ t ∈ unpaid F, G.adj p t ≠ true
  clique : ∀ x ∈ paid F, ∀ y ∈ paid F, x ≠ y → G.adj x y = true

namespace BlindFive

theorem fiveUnpaid (five : (paid F).card = 5) : (unpaid F).card = 5 := by
  unfold paid at five
  rw [Finset.card_sdiff_of_subset (unpaidIn F),F.ten] at five
  omega

theorem bigUnpaid (A : Frame F) (many : ∀ f ∈ F.U, 2 ≤ (missed F f).card)
    (Q : BlindFive F) :
    (∀ t ∈ unpaid F, degreeOn G (unpaid F) t ≤ 2) ∧
    ∃ x ∈ unpaid F, degreeOn G (unpaid F) x = 2 := by
  have five := fiveUnpaid Q.five
  have bound (x : Fin n) (hx : x ∈ F.U) : (touches G (unpaid F) x).card ≤ 3 := by
    have nb := many x hx
    have total := missesCount F x
    omega
  have small (t : Fin n) (ht : t ∈ unpaid F) : degreeOn G (unpaid F) t ≤ 2 := by
    have b := bound t (unpaidIn F ht)
    rw [touchDegree G _ t ht] at b
    omega
  refine ⟨small,?_⟩
  by_contra no
  have upper (t : Fin n) (ht : t ∈ unpaid F) : (touches G (unpaid F) t).card ≤ 2 := by
    have b := small t ht
    have ne : degreeOn G (unpaid F) t ≠ 2 := fun e => no ⟨t,ht,e⟩
    rw [touchDegree G _ t ht]
    omega
  have tSum := Finset.sum_le_sum upper
  rw [constantCount,five] at tSum
  have others (x : Fin n) (hx : x ∈ (paid F).erase Q.p) :
      (touches G (unpaid F) x).card ≤ 3 := bound x (paidIn F (Finset.mem_erase.mp hx).2)
  have pSum := Finset.sum_le_sum others
  rw [constantCount,Finset.card_erase_of_mem Q.pi,Q.five] at pSum
  have empty : (touches G (unpaid F) Q.p).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨tu,hit⟩ := Finset.mem_filter.mp ht
    rcases hit with eq | edge
    · exact (Finset.mem_sdiff.mp Q.pi).2 (eq ▸ tu)
    · exact Q.blind t tu edge
  have restore := Finset.sum_erase_add (paid F) (fun x => (touches G (unpaid F) x).card) Q.pi
  have splitSum : (∑ x ∈ paid F, (touches G (unpaid F) x).card) +
      (∑ x ∈ unpaid F, (touches G (unpaid F) x).card) =
      ∑ x ∈ F.U, (touches G (unpaid F) x).card := Finset.sum_sdiff (unpaidIn F)
  have lower := unpaidLower A
  omega

theorem paidGuard (Q : BlindFive F) (K : Finset (Fin n)) (v : Fin n)
    (vp : v ∈ paid F) (vk : v ∈ K) (x : Fin n) (xp : x ∈ paid F) (om : x ∉ K) :
    Guards G F.s K x := by
  have edge := Q.clique x xp v vp (fun eq => om (eq.symm ▸ vk))
  exact ⟨F.s,v,fun eq => F.hubOut (eq.symm ▸ paidIn F vp),
    (paidIff F _ (paidIn F xp)).mp xp,edge,Or.inl rfl,Or.inr vk⟩

theorem hasPaidNeighbor (A : Frame F) (x : Fin n) (xt : x ∈ unpaid F)
    (small : degreeOn G (unpaid F) x ≤ 2) : ∃ v ∈ paid F, G.adj x v = true := by
  by_contra no
  have sub : nbr G F.U x ⊆ nbr G (unpaid F) x := by
    intro y hy
    obtain ⟨yu,edge⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨?_,edge⟩
    by_contra off
    exact no ⟨y,Finset.mem_sdiff.mpr ⟨yu,off⟩,edge⟩
  have cap : degreeOn G F.U x ≤ degreeOn G (unpaid F) x := Finset.card_le_card sub
  have high := internalFloor A x (unpaidIn F xt)
  rw [unpaidDegree F x xt] at high
  omega

theorem easyPair (Q : BlindFive F) (A : Frame F)
    (x y : Fin n) (xt : x ∈ unpaid F) (yt : y ∈ unpaid F)
    (xy : x ≠ y) (off : G.adj x y ≠ true)
    (two : degreeOn G (unpaid F) x = 2)
    (pos : 0 < degreeOn G (unpaid F) y) (small : degreeOn G (unpaid F) y ≤ 2) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  obtain ⟨v,vp,yv⟩ := hasPaidNeighbor A y yt small
  let R := unpaid F \ {x,y}
  let K := insert v R
  have rt : R ⊆ unpaid F := Finset.sdiff_subset
  have rk : R ⊆ K := Finset.subset_insert _ _
  have vk : v ∈ K := Finset.mem_insert_self _ _
  have sub : K ⊆ F.U := by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | h
    · exact eq.symm ▸ paidIn F vp
    · exact unpaidIn F (rt h)
  have drop : ({x,y} : Finset (Fin n)) ⊆ unpaid F := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact xt
    · exact yt
  have out : v ∉ R := fun h => (Finset.mem_sdiff.mp vp).2 (rt h)
  have four : K.card = 4 := by
    unfold K
    rw [Finset.card_insert_of_notMem out]
    unfold R
    rw [Finset.card_sdiff_of_subset drop,fiveUnpaid Q.five]
    simp [xy]
  have xn : nbr G (unpaid F) x ⊆ R := by
    intro t ht
    obtain ⟨tt,e⟩ := Finset.mem_filter.mp ht
    have tx := (edgeNe G e).symm
    have ty : t ≠ y := fun eq => off (eq ▸ e)
    exact Finset.mem_sdiff.mpr ⟨tt,by simp [tx,ty]⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
  obtain ⟨zt,yz⟩ := Finset.mem_filter.mp hz
  have zx : z ≠ x := by
    intro eq
    subst z
    exact off ((G.symm x y).trans yz)
  have zy := (edgeNe G yz).symm
  have zr : z ∈ R := Finset.mem_sdiff.mpr ⟨zt,by simp [zx,zy]⟩
  apply originalOfFourKeepers F K sub four
  intro t tu om
  by_cases tt : t ∈ unpaid F
  · by_cases tx : t = x
    · subst t
      exact collectedGuards F x K (nbr G (unpaid F) x) two.ge
        (fun _ h => ⟨(Finset.mem_filter.mp h).2,Or.inr (rk (xn h))⟩)
    have ty : t = y := by
      by_contra ne
      exact om (rk (Finset.mem_sdiff.mpr ⟨tt,by simp [tx,ne]⟩))
    subst t
    exact ⟨v,z,fun eq => out (eq.symm ▸ zr),yv,yz,Or.inr vk,Or.inr (rk zr)⟩
  · exact Q.paidGuard K v vp vk t (Finset.mem_sdiff.mpr ⟨tu,tt⟩) om

theorem isolatedList (Q : BlindFive F) (A : Frame F) (x : Fin n) (xt : x ∈ unpaid F)
    (isolated : degreeOn G (unpaid F) x = 0) :
    3 ≤ (nbr G F.U x).card ∧ nbr G F.U x ⊆ (paid F).erase Q.p := by
  have high := internalFloor A x (unpaidIn F xt)
  rw [unpaidDegree F x xt] at high
  refine ⟨high,?_⟩
  intro y hy
  obtain ⟨yu,edge⟩ := Finset.mem_filter.mp hy
  have yp : y ≠ Q.p := by
    intro eq
    subst y
    exact Q.blind x xt ((G.symm _ _).trans edge)
  have yt : y ∉ unpaid F := by
    intro h
    have bad : 0 < degreeOn G (unpaid F) x :=
      Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨h,edge⟩⟩
    omega
  exact Finset.mem_erase.mpr ⟨yp,Finset.mem_sdiff.mpr ⟨yu,yt⟩⟩

theorem isolatePair (Q : BlindFive F) (A : Frame F) (x : Fin n)
    (xt : x ∈ unpaid F) (two : degreeOn G (unpaid F) x = 2)
    (isolated : ∀ t ∈ unpaid F \ touches G (unpaid F) x, degreeOn G (unpaid F) t = 0) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  let Z := unpaid F \ touches G (unpaid F) x
  have size : Z.card = 2 := by
    have sub : touches G (unpaid F) x ⊆ unpaid F := Finset.filter_subset _ _
    unfold Z
    rw [Finset.card_sdiff_of_subset sub,touchDegree G _ x xt,two,fiveUnpaid Q.five]
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (show 1 < Z.card by omega)
  have equal : Z = {i,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hi
      · exact hj
    · simp [size,ij]
  obtain ⟨di,si⟩ := Q.isolatedList A i (Finset.mem_sdiff.mp hi).1 (isolated i hi)
  obtain ⟨dj,sj⟩ := Q.isolatedList A j (Finset.mem_sdiff.mp hj).1 (isolated j hj)
  have cap := Finset.card_le_card (Finset.union_subset si sj)
  rw [Finset.card_erase_of_mem Q.pi,Q.five] at cap
  have both := Finset.card_union_add_card_inter (nbr G F.U i) (nbr G F.U j)
  obtain ⟨B,common,sz⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ (nbr G F.U i ∩ nbr G F.U j).card by omega)
  have bp : B ⊆ paid F := fun _ h => (Finset.mem_erase.mp (si (Finset.mem_inter.mp (common h)).1)).2
  let R := nbr G (unpaid F) x
  let K := R ∪ B
  have rt : R ⊆ unpaid F := Finset.filter_subset _ _
  have rk : R ⊆ K := fun _ h => Finset.mem_union.mpr (Or.inl h)
  have bk : B ⊆ K := fun _ h => Finset.mem_union.mpr (Or.inr h)
  have sub : K ⊆ F.U :=
    Finset.union_subset (fun _ h => unpaidIn F (rt h)) (fun _ h => paidIn F (bp h))
  have djoint : Disjoint R B := Finset.disjoint_left.mpr
    (fun _ hr hb => (Finset.mem_sdiff.mp (bp hb)).2 (rt hr))
  have four : K.card = 4 := by
    unfold K
    rw [Finset.card_union_of_disjoint djoint,sz,show R.card = 2 from two]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  apply originalOfFourKeepers F K sub four
  intro t tu om
  by_cases tt : t ∈ unpaid F
  · by_cases tx : t = x
    · subst t
      exact collectedGuards F x K R two.ge
        (fun _ h => ⟨(Finset.mem_filter.mp h).2,Or.inr (rk h)⟩)
    have tz : t ∈ Z := by
      apply Finset.mem_sdiff.mpr
      refine ⟨tt,?_⟩
      intro h
      rcases (Finset.mem_filter.mp h).2 with eq | edge
      · exact tx eq
      · exact om (rk (Finset.mem_filter.mpr ⟨tt,edge⟩))
    rw [equal] at tz
    apply collectedGuards F t K B sz.ge
    intro y hy
    obtain ⟨iy,jy⟩ := Finset.mem_inter.mp (common hy)
    refine ⟨?_,Or.inr (bk hy)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at tz
    rcases tz with rfl | rfl
    · exact (Finset.mem_filter.mp iy).2
    · exact (Finset.mem_filter.mp jy).2
  · exact Q.paidGuard K v (bp hv) (bk hv) t (Finset.mem_sdiff.mpr ⟨tu,tt⟩) om

end BlindFive

theorem originalOfBlindFive (A : Frame F) (Q : BlindFive F) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  by_cases anchor : ∃ f ∈ F.U, (missed F f).card ≤ 1
  · obtain ⟨f,hf,few⟩ := anchor
    exact originalOfAtMostOneMiss A f hf few
  have many (f : Fin n) (hf : f ∈ F.U) : 2 ≤ (missed F f).card := by
    by_contra h
    exact anchor ⟨f,hf,by omega⟩
  obtain ⟨small,x,xt,two⟩ := BlindFive.bigUnpaid A many Q
  by_cases easy : ∃ y ∈ unpaid F \ touches G (unpaid F) x, 0 < degreeOn G (unpaid F) y
  · obtain ⟨y,hy,pos⟩ := easy
    obtain ⟨yt,off⟩ := Finset.mem_sdiff.mp hy
    have xy : x ≠ y := fun eq => off (Finset.mem_filter.mpr ⟨yt,Or.inl eq.symm⟩)
    have ne : G.adj x y ≠ true := fun e => off (Finset.mem_filter.mpr ⟨yt,Or.inr e⟩)
    exact Q.easyPair A x y xt yt xy ne two pos (small y yt)
  · apply Q.isolatePair A x xt two
    intro t ht
    by_contra h
    exact easy ⟨t,ht,by omega⟩

#print axioms originalOfBlindFive
end Formal384b.H11SinglePendant
