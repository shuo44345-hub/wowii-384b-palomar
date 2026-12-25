module

public import H11TrueLinkDec12
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Exact root ranks and a sharp bound on the number of unguarded sites.
There are no supplied triangle counts and no restriction on the leaf neighbor. -/
namespace Formal384b.Q15Root
open H11Rank H11SinglePendant

variable {n : Nat} {G : Graph n}

theorem rootRank (G : Graph n) (a b t z : Fin n) (P : Finset (Fin n))
    (ab : G.adj a b = true) (atip : G.adj a t = true) (btip : G.adj b t = true)
    (ao : a ∉ P) (bo : b ∉ P) (toff : t ∉ P)
    (leaf : G.degree z = 1)
    (tip : ∀ x, G.adj t x = true → x = a ∨ x = b)
    (cover : ∀ x, G.adj a x = true → x = b ∨ x = t ∨ x = z ∨ x ∈ P) :
    G.trianglesAt a = 1 + (nbr G P a ∩ nbr G P b).card + edgeCount G (nbr G P a) := by
  let W := insert t (insert a P)
  have aW : a ∈ W := by simp [W]
  have bW : b ∉ W := by
    simp [W,bo,(edgeNe G ab).symm,edgeNe G btip]
  have support : Supported G (insert b W) a := by
    intro y w ay aw yw
    rcases cover y ay with yb | yt | yz | yp
    · exact Finset.mem_insert.mpr (Or.inl yb)
    · simp [W,yt]
    · have two : 2 ≤ G.degree y := by
        have card : ({a,w} : Finset (Fin n)).card = 2 := by simp [edgeNe G aw]
        rw [← card]
        apply degreeLower
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (G.symm _ _).trans ay
        · exact yw
      rw [yz,leaf] at two
      omega
    · simp [W,yp]
  have h := splitHubRank G W b a bW aW support
  have seteq : nbr G W a = insert t (nbr G P a) := by
    simp [W,nbr,Finset.filter_insert,atip,G.loopless]
  have out : t ∉ nbr G P a := fun h => toff (Finset.mem_filter.mp h).1
  have silent : degreeOn G (nbr G P a) t = 0 := by
    unfold degreeOn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hy
    have yp := (Finset.mem_filter.mp h1).1
    rcases tip y h2 with rfl | rfl
    · exact ao yp
    · exact bo yp
  have paid : degreeOn G (insert t (nbr G P a)) b = (nbr G P a ∩ nbr G P b).card + 1 := by
    have eq : (insert t (nbr G P a)).filter (fun y => G.adj b y = true) =
        insert t (nbr G P a ∩ nbr G P b) := by
      ext y
      by_cases e : y = t
      · subst y; simp [btip]
      · simp [e,nbr,and_assoc,and_left_comm]
    unfold degreeOn
    rw [eq,Finset.card_insert_of_notMem (fun ht => out (Finset.mem_inter.mp ht).1)]
  rw [if_pos ab,seteq,edgeInsert G _ _ out,silent,paid] at h
  omega

structure Ear (G : Graph n) where
  a : Fin n
  b : Fin n
  t : Fin n
  z : Fin n
  ab : G.adj a b = true
  atip : G.adj a t = true
  btip : G.adj b t = true
  az : a ≠ z
  bz : b ≠ z
  tz : t ≠ z
  leaf : G.degree z = 1
  two : G.degree t = 2
  tip : ∀ x, G.adj t x = true → x = a ∨ x = b

namespace Ear

def free (E : Ear G) : Finset (Fin n) :=
  Finset.univ \ ({E.a,E.b,E.t,E.z} : Finset (Fin n))

def paid (E : Ear G) : Finset (Fin n) :=
  E.free.filter (fun y => G.adj E.a y = true ∨ G.adj E.b y = true ∨ G.adj E.z y = true)

def unguarded (E : Ear G) := E.free \ E.paid

theorem freeCard (E : Ear G) : E.free.card = n - 4 := by
  unfold free
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [edgeNe G E.ab,edgeNe G E.atip,edgeNe G E.btip,E.az,E.bz,E.tz]

theorem rootFloor (E : Ear G) (q : triangleValueCount G = n) :
    2 ≤ G.trianglesAt E.a ∧ 2 ≤ G.trianglesAt E.b ∧ G.trianglesAt E.a ≠ G.trianglesAt E.b := by
  let H := (Finset.univ : Finset (Fin n)) \ {E.t,E.z}
  have card : H.card = n - 2 := by
    unfold H
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [E.tz]
  have aH : E.a ∈ H := by simp [H,edgeNe G E.atip,E.az]
  have bH : E.b ∈ H := by simp [H,edgeNe G E.btip,E.bz]
  have sat : H.card + 2 ≤ triangleValueCount G := by
    have pos := Finset.card_pos.mpr ⟨E.a,aH⟩
    omega
  have outside : ∀ y, y ∉ H → G.degree y ≤ 2 := by
    intro y hy
    simp [H] at hy
    by_cases yt : y = E.t
    · rw [yt,E.two]
    · rw [hy yt,E.leaf]; omega
  obtain ⟨inj,floor⟩ := separation G H sat outside
  exact ⟨floor _ aH,floor _ bH,fun eq => edgeNe G E.ab (inj aH bH eq)⟩

theorem rootRanks (E : Ear G) :
    G.trianglesAt E.a = 1 + (nbr G E.paid E.a ∩ nbr G E.paid E.b).card +
      edgeCount G (nbr G E.paid E.a) ∧
    G.trianglesAt E.b = 1 + (nbr G E.paid E.b ∩ nbr G E.paid E.a).card +
      edgeCount G (nbr G E.paid E.b) := by
  have ao : E.a ∉ E.paid := by simp [paid,free]
  have bo : E.b ∉ E.paid := by simp [paid,free]
  have toff : E.t ∉ E.paid := by simp [paid,free]
  constructor
  · apply rootRank G _ _ _ E.z _ E.ab E.atip E.btip ao bo toff E.leaf E.tip
    intro x hx
    by_cases xb : x = E.b
    · exact Or.inl xb
    by_cases xt : x = E.t
    · exact Or.inr (Or.inl xt)
    by_cases xz : x = E.z
    · exact Or.inr (Or.inr (Or.inl xz))
    exact Or.inr (Or.inr (Or.inr (by simp [paid,free,xb,xt,xz,(edgeNe G hx).symm,hx])))
  · apply rootRank G _ _ _ E.z _ ((G.symm _ _).trans E.ab) E.btip E.atip bo ao toff E.leaf
      (fun x hx => (E.tip x hx).symm)
    intro x hx
    by_cases xa : x = E.a
    · exact Or.inl xa
    by_cases xt : x = E.t
    · exact Or.inr (Or.inl xt)
    by_cases xz : x = E.z
    · exact Or.inr (Or.inr (Or.inl xz))
    exact Or.inr (Or.inr (Or.inr (by simp [paid,free,xa,xt,xz,(edgeNe G hx).symm,hx])))

theorem paidLower (E : Ear G) (q : triangleValueCount G = n) : 2 ≤ E.paid.card := by
  by_contra small
  have few : E.paid.card ≤ 1 := by omega
  have zero (u : Fin n) : edgeCount G (nbr G E.paid u) = 0 := by
    unfold edgeCount
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    have xy := Finset.card_le_one.mp few x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    subst y
    simp [oriented]
  obtain ⟨ha,hb⟩ := E.rootRanks
  rw [zero E.a] at ha
  rw [zero E.b,Finset.inter_comm] at hb
  exact (E.rootFloor q).2.2 (ha.trans hb.symm)

theorem atMostNine {J : Graph 15} (E : Ear J) (q : triangleValueCount J = 15) :
    E.unguarded.card ≤ 9 := by
  have sub : E.paid ⊆ E.free := Finset.filter_subset _ _
  have h := E.paidLower q
  unfold unguarded
  rw [Finset.card_sdiff_of_subset sub,E.freeCard]
  omega

#print axioms rootRank
#print axioms rootRanks
#print axioms atMostNine
end Ear
end Formal384b.Q15Root
