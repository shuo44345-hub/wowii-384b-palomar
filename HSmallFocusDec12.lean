module

public import HSmallBonusDec12

@[expose] public section

/-! If a high vertex has a double augmentation, there are two different
ordinary ears available at it. In particular one arbitrarily prescribed
other high endpoint can be avoided. -/
namespace Formal384b.OddBonus
open H11SinglePendant (actualHigh actualHighCard memHigh edgeNe degreeAtLeastThree)
open H11Rank (nbr degreeOn)
open H11Carry (Pack)
open H11Reserve (contactBudget contactMem shortMem Avoids)
open FreeEar (keepTwo victory)
variable {n : Nat} {G : Graph n} {P : Pack G} {x y e : Fin n}
set_option maxHeartbeats 230000

def PairAt (G : Graph n) (x y : Fin n) : Prop :=
  ∃ a, G.degree a = 2 ∧ ∀ z ∈ actualHigh G, G.adj a z = true → z = x ∨ z = y

def Good (G : Graph n) (K : Finset (Fin n)) : Prop :=
  ∀ z ∈ actualHigh G, z ∉ K → 2 ≤ degreeOn G K z + extra G z

namespace Case
variable (C : Case G P)
include C

theorem chooseTip (xh : x ∈ actualHigh G) (pos : 0 < extra G x)
    (eh : e ∈ actualHigh G) :
    ∃ a ∈ P.C, G.adj x a = true ∧ (2 ≤ extra G x → x ≠ e → G.adj e a ≠ true) := by
  have many := guards G P xh
  by_contra no
  have posx : 0 < degreeOn G P.C x := pos.trans_le many
  obtain ⟨a,ax⟩ := Finset.card_pos.mp posx
  obtain ⟨ac,xa⟩ := Finset.mem_filter.mp ax
  have two : 2 ≤ extra G x := by
    by_contra no2
    exact no ⟨a,ac,xa,fun h => False.elim (no2 h)⟩
  have ne : x ≠ e := by
    intro eq
    exact no ⟨a,ac,xa,fun _ h => False.elim (h eq)⟩
  have sub : nbr G P.C x ⊆ nbr G P.C e := by
    intro t tx
    obtain ⟨tc,xt⟩ := Finset.mem_filter.mp tx
    exact Finset.mem_filter.mpr ⟨tc,by
      by_contra none
      exact no ⟨t,tc,xt,fun _ _ => none⟩⟩
  have large : 2 ≤ degreeOn G P.C x := two.trans many
  exact ne (C.unique xh eh large (large.trans (Finset.card_le_card sub)))

theorem partner (xh : x ∈ actualHigh G) (pos : 0 < extra G x)
    (eh : e ∈ actualHigh G) :
    ∃ y ∈ actualHigh G, 0 < extra G y ∧ (x = y ∨ G.adj x y = true) ∧
      (2 ≤ extra G x → x ≠ y ∧ e ≠ y) ∧ PairAt G x y := by
  obtain ⟨a,ac,xa,avoid⟩ := C.chooseTip xh pos eh
  have da := P.two a ac
  have ax := (G.symm _ _).trans xa
  obtain ⟨b,xb,ab⟩ := C.paid x a xa
  have ends (z) (az : G.adj a z = true) : z = x ∨ z = b := by
    by_contra no
    have atLeast := degreeAtLeastThree G a z x b (fun h => no (.inl h))
      (fun h => no (.inr h)) (edgeNe G xb) az ax ab
    omega
  by_cases bh : b ∈ actualHigh G
  · have posb := adds G C.paid da.le ((G.symm _ _).trans ab)
    refine ⟨b,bh,posb,.inr xb,?_,a,da,fun z _ az => ends z az⟩
    intro two
    refine ⟨edgeNe G xb,?_⟩
    intro eq
    subst e
    exact avoid two (edgeNe G xb) ((G.symm _ _).trans ab)
  refine ⟨x,xh,pos,.inl rfl,?_,a,da,?_⟩
  · intro two
    have budget := (contactBudget G P.C C.bad P.two P.ind).1
    have first := contactMem G P.C x ((memHigh G _).mp xh) 2 (by omega)
      (two.trans (guards G P xh))
    have lo : G.degree b ≤ 2 := by rw [memHigh] at bh; omega
    have second := shortMem G P.C a b ac da lo ab
    have m := Finset.card_pos.mpr ⟨x,first⟩
    have k := Finset.card_pos.mpr ⟨a,second⟩
    omega
  intro z zh az
  rcases ends z az with h|rfl
  · exact .inl h
  exact False.elim (bh zh)

omit C in
theorem safeSet (P : Pack G) {K : Finset (Fin n)} (sub : K ⊆ actualHigh G)
    (ok : Good G K) (v : Fin n) (mem : v ∈ actualHigh G \ K) :
    Avoids G (actualHigh G \ K) v := by
  obtain ⟨vh,vk⟩ := Finset.mem_sdiff.mp mem
  have off (a) (ac : a ∈ P.C) : a ∉ actualHigh G := by
    rw [memHigh,P.two a ac]
    omega
  have dis : Disjoint (nbr G K v) (nbr G P.C v) := by
    apply Finset.disjoint_left.mpr
    intro a ak ac
    exact off a (Finset.mem_filter.mp ac).1 (sub (Finset.mem_filter.mp ak).1)
  apply keepTwo G (K ∪ P.C)
  · intro a ha hs
    obtain ⟨ah,no⟩ := Finset.mem_sdiff.mp hs
    exact (Finset.mem_union.mp ha).elim no (fun ac => off a ac ah)
  have sum : degreeOn G (K ∪ P.C) v = degreeOn G K v + degreeOn G P.C v := by
    unfold degreeOn
    rw [Finset.filter_union]
    exact Finset.card_union_of_disjoint dis
  rw [sum]
  exact (ok v vh vk).trans (Nat.add_le_add_left (guards G P vh) _)

theorem small {K : Finset (Fin n)} (sub : K ⊆ actualHigh G)
    (count : 2*K.card + 2 ≤ G.highCount) (ok : Good G K) : False := by
  apply C.bad
  apply victory G (actualHigh G \ K) _ (safeSet P sub ok)
  rw [C.tight,Finset.card_sdiff_of_subset sub,actualHighCard]
  omega

theorem withTip {K : Finset (Fin n)} (sub : K ⊆ actualHigh G)
    (count : 2*K.card ≤ G.highCount) (ok : Good G K)
    (mate : PairAt G x y) (xk : x ∈ K) (yk : y ∈ K) : False := by
  obtain ⟨a,da,ends⟩ := mate
  let S := actualHigh G \ K
  have ao : a ∉ S := by
    intro h
    have hi := (memHigh G _).mp (Finset.mem_sdiff.mp h).1
    omega
  have no (v) (hv : v ∈ S) : G.adj a v ≠ true := by
    intro av
    obtain ⟨vh,vk⟩ := Finset.mem_sdiff.mp hv
    rcases ends v vh av with rfl | rfl
    · exact vk xk
    exact vk yk
  apply C.bad
  apply victory G (insert a S)
  · rw [Finset.card_insert_of_notMem ao,C.tight]
    have size : S.card = G.highCount - K.card := by
      rw [show S = actualHigh G \ K from rfl,Finset.card_sdiff_of_subset sub,actualHighCard]
    omega
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl|vs
  · have all : 2 ≤ degreeOn G Finset.univ v := by rw [H11Strict.degreeAll,da]
    obtain ⟨u,hu,w,hw,ne⟩ := Finset.one_lt_card.mp all
    have vu := (Finset.mem_filter.mp hu).2
    have vw := (Finset.mem_filter.mp hw).2
    exact ⟨u,w,ne,vu,vw,fun h => (Finset.mem_insert.mp h).elim (Ne.symm (edgeNe G vu))
      (fun us => no u us vu),fun h => (Finset.mem_insert.mp h).elim (Ne.symm (edgeNe G vw))
      (fun ws => no w ws vw)⟩
  obtain ⟨u,w,ne,vu,vw,uo,wo⟩ := safeSet P sub ok v vs
  have va : G.adj v a ≠ true := fun e => no v vs ((G.symm _ _).trans e)
  exact ⟨u,w,ne,vu,vw,fun h => (Finset.mem_insert.mp h).elim (fun e => va (e ▸ vu)) uo,
    fun h => (Finset.mem_insert.mp h).elim (fun e => va (e ▸ vw)) wo⟩
end Case

#print axioms Case.partner
#print axioms Case.small
#print axioms Case.withTip
end Formal384b.OddBonus
