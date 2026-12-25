module

public import H11StrictDuoDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n} {A B : Nodes n} {a b x z : Fin n}

theorem twoOff {S T : Nodes n} (two : S.card = 2) (out : ∀ y ∈ S, y ∉ T)
    (edges : ∀ y ∈ S, G.adj x y = true) : 2 ≤ off G T x := by
  rw [← two]
  apply Finset.card_le_card
  intro y sy
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out _ sy⟩,edges _ sy⟩

namespace Duo
variable (D : Duo G A B a b)
include D

theorem centersOff : Centers G A (B.erase b) (nbr G B a) := by
  have sub : nbr G B a ⊆ B.erase b := by
    intro y hy
    obtain ⟨yb,ay⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_erase.mpr ⟨?_,yb⟩
    intro eq
    subst y
    exact D.notAdjacent ay
  refine ⟨D.C.apart.symm.mono (Finset.erase_subset _ _) (Finset.Subset.refl _),sub,
    D.centers.two,?_⟩
  intro y hy
  obtain ⟨h,out⟩ := Finset.mem_sdiff.mp hy
  exact D.centers.thin _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h).2,out⟩)

theorem tight (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 7) :
    G.trianglesAt x = edgeCount G (B.erase b) + (B.erase b).card ∧
    edgeCount G (B.erase b) + 1 = (B.erase b).card := by
  have le := (D.reduced xr).bound
  have w := D.four
  have cap := D.atMostThree
  omega

theorem extra (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 7) :
    ∃ z ∈ nbr G A b, Thin.Full G (B.erase b) x z := by
  obtain ⟨eq,lim⟩ := D.tight xr rank
  obtain ⟨z,full⟩ := (D.reduced xr).tight (by rw [D.four]; decide) eq
  have za := D.centersOff.forceSide lim (by rw [D.four]; decide) full
  refine ⟨z,?_,full⟩
  by_contra out
  have zr : z ∈ rest G A b := Finset.mem_sdiff.mpr ⟨za,out⟩
  have xa := restIn G A b xr
  have xout : x ∉ B.erase b := fun h => D.C.outside xa (Finset.mem_erase.mp h).2
  have f := (D.reduced zr).twin xout full
  exact edgeNe G full.edge (D.C.ranks xa za (eq.trans f.symm))

theorem kept {y : Fin n} (yc : y ∈ nbr G B a) :
    y ∉ rest G A b ∪ rest G B a := by
  intro h
  rcases Finset.mem_union.mp h with l | r
  · exact D.C.outside (restIn _ _ _ l) (Finset.mem_filter.mp yc).1
  · exact (Finset.mem_sdiff.mp r).2 yc

theorem guarded (edges : ∀ y ∈ nbr G B a, G.adj x y = true) :
    2 ≤ off G (rest G A b ∪ rest G B a) x :=
  twoOff D.centers.two (fun _ hy => D.kept hy) edges

theorem safeA : 2 ≤ off G (rest G A b ∪ rest G B a) a :=
  D.guarded (fun _ hy => (Finset.mem_filter.mp hy).2)

theorem safeOther (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 7)
    (zc : z ∈ nbr G A b) (full : Thin.Full G (B.erase b) x z)
    (v : Fin n) (vr : v ∈ rest G B a) : 2 ≤ off G (rest G A b ∪ rest G B a) v := by
  by_cases vb : v = b
  · subst v
    rw [Finset.union_comm]
    exact D.swap.safeA
  obtain ⟨vB,out⟩ := Finset.mem_sdiff.mp vr
  have vn := Finset.mem_erase.mpr ⟨vb,vB⟩
  have lim := (D.tight xr rank).2
  obtain ⟨w,wc,vw⟩ := D.centersOff.meets lim v (Finset.mem_sdiff.mpr ⟨vn,out⟩)
  have zo : z ∉ rest G A b ∪ rest G B a := by rw [Finset.union_comm]; exact D.swap.kept zc
  have zw : z ≠ w := by
    intro e
    have za := (Finset.mem_filter.mp zc).1
    have wb := (Finset.mem_filter.mp wc).1
    subst w
    exact D.C.outside za wb
  have two : ({z,w} : Nodes n).card = 2 := by simp [zw]
  apply twoOff two
  · intro y hy
    rcases Finset.mem_insert.mp hy with eq | eq
    · subst y; exact zo
    · have e := Finset.mem_singleton.mp eq
      subst y; exact D.kept wc
  · intro y hy
    rcases Finset.mem_insert.mp hy with eq | eq
    · subst y; exact (G.symm _ _).trans (full.other _ vn)
    · have e := Finset.mem_singleton.mp eq
      subst y; exact vw

end Duo
#print axioms Duo.extra
#print axioms Duo.safeOther
end Formal384b.H11Strict
