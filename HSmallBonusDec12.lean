module

public import HAnyEraseZeroDec12
public import H11CarriersDec12

@[expose] public section

/-! In a tight triangle-supported counterexample project to its actual
high vertices H. The internal rank is augmented by 0, 1 or 2; the last
value can occur at most once. A positive augmentation is a usable
external guard, not an arbitrary annotation on H. -/
namespace Formal384b.OddBonus
open H11SinglePendant (actualHigh actualHighCard memHigh edgeNe)
open H11Rank (edgeCount nbr degreeOn edgeInsert separation)
open H11Strict (edgeMono trueRank)
open H11Carry (Pack rankCharge)
open H11Reserve (contactBudget contactMem repeatHigh highContact)
open FreeEar (Paid Win values value_card)
variable {n : Nat} {G : Graph n} {P : Pack G}
set_option maxHeartbeats 230000

def base (G : Graph n) (x : Fin n) := edgeCount G (nbr G (actualHigh G) x)
def extra (G : Graph n) (x : Fin n) := G.trianglesAt x - base G x

theorem add_rank (G : Graph n) (x : Fin n) : base G x + extra G x = G.trianglesAt x := by
  have sub : nbr G (actualHigh G) x ⊆ nbr G Finset.univ x := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  have le := edgeMono G sub
  rw [← trueRank] at le
  exact Nat.add_sub_of_le le

theorem guards (G : Graph n) (P : Pack G) {x} (hi : x ∈ actualHigh G) :
    extra G x ≤ degreeOn G P.C x := by
  have bound := rankCharge G P.C P.cover P.two x hi
  unfold extra base
  omega

theorem adds (G : Graph n) (paid : Paid G) {x a} (low : G.degree a ≤ 2)
    (xa : G.adj x a = true) : 0 < extra G x := by
  obtain ⟨z,xz,az⟩ := paid x a xa
  let W := nbr G (actualHigh G) x
  let U := insert z W
  have out : a ∉ U := by
    intro h
    rcases Finset.mem_insert.mp h with eq|am
    · exact edgeNe G az eq
    have := (memHigh G a).mp (Finset.mem_filter.mp am).1
    omega
  have sub : insert a U ⊆ nbr G Finset.univ x := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hv with rfl|vu
    · exact xa
    rcases Finset.mem_insert.mp vu with rfl|vw
    · exact xz
    exact (Finset.mem_filter.mp vw).2
  have hi := edgeMono G sub
  rw [← trueRank,edgeInsert G U a out] at hi
  have mn : base G x ≤ edgeCount G U := edgeMono G (Finset.subset_insert _ W)
  have pos : 0 < degreeOn G U a :=
    Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,az⟩⟩
  unfold extra
  omega

structure Case (G : Graph n) (P : Pack G) : Prop where
  bad : ¬ Win G
  paid : Paid G
  tight : triangleValueCount G = G.highCount + 2

namespace Case
variable (C : Case G P)
include C

theorem ranks :
    Set.InjOn G.trianglesAt (↑(actualHigh G) : Set (Fin n)) ∧
    ∀ v ∈ actualHigh G, 2 ≤ G.trianglesAt v := by
  apply separation
  · rw [actualHighCard,C.tight]
  intro v hv
  rw [memHigh] at hv
  omega

theorem bound {x} (hi : x ∈ actualHigh G) : extra G x ≤ 2 := by
  have budget := (contactBudget G P.C C.bad P.two P.ind).2.1
  have mx := guards G P hi
  by_contra no
  have mem := contactMem G P.C x ((memHigh G _).mp hi) 3 (by omega) (by omega)
  have pos := Finset.card_pos.mpr ⟨x,mem⟩
  omega

theorem unique {x y} (hi : x ∈ actualHigh G) (hj : y ∈ actualHigh G)
    (dx : 2 ≤ degreeOn G P.C x) (dy : 2 ≤ degreeOn G P.C y) : x = y := by
  have budget := (contactBudget G P.C C.bad P.two P.ind).1
  have mx := contactMem G P.C x ((memHigh G _).mp hi) 2 (by omega) dx
  have my := contactMem G P.C y ((memHigh G _).mp hj) 2 (by omega) dy
  by_contra ne
  have too := Finset.one_lt_card.mpr ⟨x,mx,y,my,ne⟩
  omega

theorem distinct {x y} (hi : x ∈ actualHigh G) (hj : y ∈ actualHigh G)
    (dx : 2 ≤ extra G x) (dy : 2 ≤ extra G y) : x = y :=
  C.unique hi hj (dx.trans (guards G P hi)) (dy.trans (guards G P hj))

theorem nonzero : ∃ x ∈ actualHigh G, 0 < extra G x := by
  have low : ∃ a, G.degree a ≤ 2 ∧ G.trianglesAt a ≠ 0 := by
    by_contra none
    let D := (actualHigh G).image G.trianglesAt
    have sub : values G ⊆ insert 0 D := by
      intro t ht
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
      by_cases hi : a ∈ actualHigh G
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨a,hi,rfl⟩))
      rw [memHigh] at hi
      exact Finset.mem_insert.mpr (.inl (by by_contra nz; exact none ⟨a,by omega,nz⟩))
    have count := (Finset.card_le_card sub).trans (Finset.card_insert_le 0 D)
    have cap : D.card ≤ (actualHigh G).card := Finset.card_image_le
    rw [value_card,C.tight] at count
    rw [actualHighCard] at cap
    omega
  obtain ⟨a,lo,nz⟩ := low
  have two : G.degree a = 2 := by
    by_contra no
    have deg : G.degree a - 1 = 0 := by omega
    have b := G.two_mul_trianglesAt_le_degree_product a
    rw [deg,Nat.mul_zero] at b
    omega
  obtain ⟨x,hi,ax⟩ := highContact G C.bad a two
  exact ⟨x,(memHigh G _).mpr hi,adds G C.paid lo ((G.symm _ _).trans ax)⟩
end Case

#print axioms adds
#print axioms Case.distinct
#print axioms Case.nonzero
end Formal384b.OddBonus
