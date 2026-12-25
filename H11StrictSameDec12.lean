module

public import H11StrictFragileDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n : Nat} {G : Graph n} {A B : Nodes n}

/-- A vertex with complete link cannot have a neighbor of smaller rank.
Swap the two endpoints within the closed neighborhood to compare links. -/
theorem fullLower (G : Graph n) (x y : Fin n) (xy : G.adj x y = true)
    (full : G.degree x * (G.degree x - 1) ≤ 2 * G.trianglesAt x) :
    G.trianglesAt x ≤ G.trianglesAt y := by
  let N := nbr G Finset.univ x
  have ny : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xy⟩
  have nx : x ∉ N := by simp [N,nbr,G.loopless]
  have clique := fullLink G Finset.univ x (Finset.mem_univ _)
    (fun _ _ _ _ _ => Finset.mem_univ _) (by rw [degreeAll]; exact full)
  have sub : insert x (N.erase y) ⊆ nbr G Finset.univ y := by
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp ht with h | e
    · subst t; exact (G.symm _ _).trans xy
    · obtain ⟨ne,tn⟩ := Finset.mem_erase.mp e
      exact clique y ny t tn ne.symm
  have cmp : degreeOn G N y ≤ degreeOn G (N.erase y) x := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨tn,yt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(edgeNe G yt).symm,tn⟩,
      (Finset.mem_filter.mp tn).2⟩
  rw [trueRank G x,trueRank G y]
  apply le_trans _ (edgeMono G sub)
  change edgeCount G N ≤ _
  rw [edgeInsert G (N.erase y) x (fun h => nx (Finset.mem_erase.mp h).2),edgeErase G ny]
  omega

namespace Counter
variable (C : Counter G A B)
include C

theorem fragileRanks {x y : Fin n} (fx : x ∈ fragile G A) (ya : y ∈ A)
    (edge : G.adj x y = true) : G.trianglesAt x ≤ G.trianglesAt y := by
  have low := C.ten.low y (C.leftIn ya)
  by_cases small : G.trianglesAt x ≤ 2
  · exact small.trans low
  apply fullLower G x y edge
  rw [(C.shape x fx).2.2.1]
  omega

theorem apartFragile {x y : Fin n} (fx : x ∈ fragile G A) (fy : y ∈ fragile G A) :
    G.adj x y ≠ true := by
  intro edge
  have xa := fragIn G A fx
  have ya := fragIn G A fy
  have a := C.fragileRanks fx ya edge
  have b := C.fragileRanks fy xa ((G.symm _ _).trans edge)
  exact edgeNe G edge (C.ranks xa ya (Nat.le_antisymm a b))

theorem sameEmpty (two : (fragile G A).card = 2) (none : (fragile G B).card = 0) :
    edgeCount G (A \ fragile G A) = 0 := by
  obtain ⟨a,c,ne,pair⟩ := Finset.card_eq_two.mp two
  have fa : a ∈ fragile G A := by rw [pair]; simp
  have fc : c ∈ fragile G A := by rw [pair]; simp
  have aa := fragIn G A fa
  have ca := fragIn G A fc
  have ce : c ∈ A.erase a := Finset.mem_erase.mpr ⟨ne.symm,ca⟩
  have eq : A \ fragile G A = (A.erase a).erase c := by
    ext x
    simp only [pair,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
    simp only [ne_eq,not_or,and_assoc,and_left_comm,and_comm]
  have d := degreeAdd G (A.erase a) a c (Finset.notMem_erase _ _)
  rw [Finset.insert_erase aa,bitOff _ _ _ (C.apartFragile fc fa),(C.shape c fc).1] at d
  have h := C.matching none
  rw [edgeErase G aa,edgeErase G ce,(C.shape a fa).1] at h
  rw [eq]
  omega

theorem noSame (two : (fragile G A).card = 2) (none : (fragile G B).card = 0) : False := by
  obtain ⟨a,c,ne,pair⟩ := Finset.card_eq_two.mp two
  have fa : a ∈ fragile G A := by rw [pair]; simp
  have fc : c ∈ fragile G A := by rw [pair]; simp
  have da : (nbr G B a).card = 2 := (C.shape _ fa).2.1
  have dc : (nbr G B c).card = 2 := (C.shape _ fc).2.1
  have le := Finset.card_union_le (nbr G B a) (nbr G B c)
  have less : (nbr G B a ∪ nbr G B c).card < B.card := by rw [C.swap.five]; omega
  obtain ⟨x,xb,notHit⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  have clear (y : Fin n) (fy : y ∈ fragile G A) : G.adj y x ≠ true := by
    intro edge
    apply notHit
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at fy
    rcases fy with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨xb,edge⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨xb,edge⟩))
  have thin := C.swap.thin x xb clear
  have t : Thin G (A \ fragile G A) x := by
    apply thin.restrict
    intro y ya xy
    exact Finset.mem_sdiff.mpr ⟨ya,fun h => clear y h ((G.symm _ _).trans xy)⟩
  have b := t.bound
  rw [C.sameEmpty two none,Finset.card_sdiff_of_subset (fragIn G A),C.five,two] at b
  have low := C.swap.fourth (by omega) x xb (by rw [Finset.card_eq_zero.mp none]; simp)
  omega

end Counter
#print axioms fullLower
#print axioms Counter.noSame
end Formal384b.H11Strict
