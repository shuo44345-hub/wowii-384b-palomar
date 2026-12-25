module

public import H11FiveBudgetDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Five
open H11Rank
variable {n : Nat} {G : Graph n}
open Cycle
namespace Case
variable (B : Case G)

theorem full (x : Fin n) (K : Finset (Fin n)) (en : 2 ≤ degreeOn G K x) :
    Guards G B.F.s K x := by
  apply collectedGuards B.F x K (nbr G K x) en
  intro y h
  obtain ⟨yk,e⟩ := Finset.mem_filter.mp h
  exact ⟨e,Or.inr yk⟩

theorem paidBy {x y : Fin n} {K : Finset (Fin n)} (sub : K ⊆ B.U)
    (xp : x ∈ B.P) (yk : y ∈ K) (e : G.adj x y = true) : Guards G B.F.s K x :=
  ⟨B.F.s,y,fun eq => B.F.hubOut (eq.symm ▸ sub yk),B.adj xp,e,Or.inl rfl,Or.inr yk⟩

theorem privateSite (i : Fin n) (im : i ∈ B.M) :
    ∃ p ∈ B.P, ∀ t ∈ B.T, G.adj p t = true → t = i := by
  obtain ⟨it,di⟩ := Finset.mem_filter.mp im
  by_contra none
  let K := B.T.erase i
  have ku : K ⊆ B.U := fun _ h => B.tu (Finset.mem_erase.mp h).2
  have size : K.card = 4 := by
    unfold K
    rw [Finset.card_erase_of_mem it,show B.T.card = 5 from B.five]
  apply B.no
  apply originalOfFourKeepers B.F K ku size
  intro z zu out
  by_cases eq : z = i
  · subst z
    have d := Link.degreeErase G B.T i i it
    rw [bitOff _ _ _ (by simp [G.loopless]),Nat.zero_add] at d
    exact B.full i K (show 2 ≤ degreeOn G K i from (d.symm.trans di).ge)
  have zp : z ∈ B.P := Finset.mem_sdiff.mpr ⟨zu,fun h => out (Finset.mem_erase.mpr ⟨eq,h⟩)⟩
  by_contra bad
  apply none
  refine ⟨z,zp,?_⟩
  intro t tt e
  by_contra ne
  exact bad (B.paidBy ku zp (Finset.mem_erase.mpr ⟨ne,tt⟩) e)

def blocked (i j p : Fin n) : Prop := ∀ t ∈ B.T, G.adj p t = true → t = i ∨ t = j

theorem blockSmall {i j p : Fin n} (h : B.blocked i j p) : B.d p ≤ 2 := by
  have sub : nbr G B.T p ⊆ ({i,j} : Finset (Fin n)) := by
    intro t ht
    obtain ⟨tt,e⟩ := Finset.mem_filter.mp ht
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h t tt e
  have le := Finset.card_le_card sub
  have cap := Finset.card_insert_le i ({j} : Finset (Fin n))
  rw [Finset.card_singleton] at cap
  exact le.trans cap

theorem pick {i j q : Fin n} (it : i ∈ B.T) (jt : j ∈ B.T) (qp : q ∈ B.P)
    (ij : i ≠ j) (off : G.adj i j ≠ true)
    (goodI : 2 ≤ bit G i q + B.d i) (goodJ : 2 ≤ bit G j q + B.d j)
    (cover : ∀ p ∈ B.P, B.blocked i j p → p = q ∨ G.adj p q = true) : False := by
  let W := (B.T.erase i).erase j
  let K := insert q W
  have jw : j ∈ B.T.erase i := Finset.mem_erase.mpr ⟨ij.symm,jt⟩
  have wt : W ⊆ B.T := fun _ h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
  have qw : q ∉ W := fun h => B.pt qp (wt h)
  have qk : q ∈ K := Finset.mem_insert_self _ _
  have ku : K ⊆ B.U := Finset.insert_subset (B.pu qp) (fun _ h => B.tu (wt h))
  have size : K.card = 4 := by
    unfold K
    rw [Finset.card_insert_of_notMem qw]
    unfold W
    rw [Finset.card_erase_of_mem jw,Finset.card_erase_of_mem it,show B.T.card = 5 from B.five]
  have count (t : Fin n) (ii : G.adj t i ≠ true) (jj : G.adj t j ≠ true) :
      degreeOn G K t = bit G t q + B.d t := by
    unfold K d W
    rw [degreeAdd G _ q t qw,Link.degreeErase G B.T t i it,
      Link.degreeErase G _ t j jw,bitOff G t i ii,bitOff G t j jj, Nat.zero_add,Nat.zero_add]
  apply B.no
  apply originalOfFourKeepers B.F K ku size
  intro z zu out
  by_cases zi : z = i
  · subst z
    apply B.full
    rw [count i (by simp [G.loopless]) off]
    exact goodI
  by_cases zj : z = j
  · subst z
    apply B.full
    rw [count j (fun e => off ((G.symm i j).trans e)) (by simp [G.loopless])]
    exact goodJ
  have zp : z ∈ B.P := Finset.mem_sdiff.mpr ⟨zu,fun h => out (Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨zj,Finset.mem_erase.mpr ⟨zi,h⟩⟩))⟩
  by_contra bad
  have blk : B.blocked i j z := by
    intro t tt e
    by_cases ti : t = i
    · exact Or.inl ti
    right
    by_contra tj
    exact bad (B.paidBy ku zp (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨tj,Finset.mem_erase.mpr ⟨ti,tt⟩⟩)) e)
  rcases cover z zp blk with eq|e
  · exact out (eq.symm ▸ qk)
  · exact bad (B.paidBy ku zp qk e)

#print axioms privateSite
#print axioms pick
end Case
end Formal384b.H11SinglePendant.Five
