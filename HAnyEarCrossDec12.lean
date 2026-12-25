module

public import HAnyEarCutDec12

@[expose] public section

/-! Every free vertex sees two vertices on the opposite side. A unique
cross-neighbor cannot be fragile: one of its three incident edges would
then belong to no triangle, contradicting the rank floor. -/
namespace Formal384b.FreeEar
open H11Rank (degreeOn nbr edgeCount)
open H11SinglePendant.Cycle (bitLe pairEdges)
open H11Strict (Nodes off fragile fragIn degreeOff degreeSum degreeAll edgeErase trueRank Thin thinOff)
variable {n : Nat} {G : Graph n} {U A B : Nodes n}

theorem cubic_paid (G : Graph n) (x : Fin n) (d : G.degree x = 3)
    (r : 2 ≤ G.trianglesAt x) (v : Fin n) (xv : G.adj x v = true) :
    ∃ z, G.adj x z = true ∧ G.adj v z = true := by
  let N := nbr G Finset.univ x
  have size : N.card = 3 := (degreeAll G x).trans d
  have vin : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xv⟩
  have two : (N.erase v).card = 2 := by rw [Finset.card_erase_of_mem vin,size]
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp two
  have split := edgeErase G vin
  rw [eq,pairEdges G a b ab] at split
  have cap := bitLe G a b
  rw [trueRank] at r
  change 2 ≤ edgeCount G N at r
  have paid : 0 < degreeOn G N v := by omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp paid
  obtain ⟨zn,vz⟩ := Finset.mem_filter.mp hz
  exact ⟨z,(Finset.mem_filter.mp zn).2,vz⟩

namespace Pair
variable (C : Pair G A B)
include C

theorem supported {x : Fin n} (fx : x ∈ fragile G A)
    (v : Fin n) (xv : G.adj x v = true) : v ∈ A ∪ B := by
  obtain ⟨a,b,d,_⟩ := C.shape x fx
  have all : degreeOn G (A ∪ B) x = 3 := by rw [degreeSum G A B C.apart x,a,b]
  have eq : nbr G (A ∪ B) x = nbr G Finset.univ x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩
    · change degreeOn G Finset.univ x ≤ degreeOn G (A ∪ B) x
      rw [degreeAll,d,all]
  have h : v ∈ nbr G Finset.univ x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xv⟩
  rw [← eq] at h
  exact (Finset.mem_filter.mp h).1

theorem blocked {v : Fin n} (va : v ∈ A) (busy : ¬ Thin G B v) :
    ∃ x ∈ fragile G B, G.adj x v = true := by
  by_contra no
  exact busy (C.thin v va (fun x hx e => no ⟨x,hx,e⟩))

theorem cross_two (v : Fin n) (va : v ∈ A) : 2 ≤ degreeOn G B v := by
  by_contra low
  have lt := C.strict v va
  have few : (nbr G (A ∪ B) v).card ≤ 1 := by
    change degreeOn G (A ∪ B) v ≤ 1
    rw [degreeSum G A B C.apart v]
    omega
  have busy : ¬ Thin G B v := by
    intro thin
    have off := (thinOff _ _ _).mp thin
    have d := C.leftHigh v va
    have eq := degreeOff G B v
    omega
  obtain ⟨x,fx,xv⟩ := C.blocked va busy
  have xu := C.rightIn (fragIn G B fx)
  have vx := (G.symm _ _).trans xv
  obtain ⟨z,xz,vz⟩ := cubic_paid G x (C.swap.shape x fx).2.2.1 (C.floor x xu) v xv
  have zu : z ∈ A ∪ B := by
    rw [Finset.union_comm]
    exact C.swap.supported fx z xz
  have xz' := Finset.card_le_one.mp few x (Finset.mem_filter.mpr ⟨xu,vx⟩)
    z (Finset.mem_filter.mpr ⟨zu,vz⟩)
  exact H11SinglePendant.edgeNe G xz xz'

end Pair
#print axioms cubic_paid
#print axioms Pair.supported
#print axioms Pair.cross_two
end Formal384b.FreeEar
