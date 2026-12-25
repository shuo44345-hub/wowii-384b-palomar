module

public import H12RealRankTransport

@[expose] public section

namespace Formal384b.H12ZeroStructure
open H11Rank (degreeOn Supported)
variable {n : Nat}

/-- With only triangle value 0 outside H, equality at |H|+1 forces
    distinct true positive values on the entire actual high set. -/
theorem positiveRanks (G : Graph n) (H : Finset (Fin n))
    (q : H.card + 1 ≤ triangleValueCount G)
    (zero : ∀ v, v ∉ H → G.trianglesAt v = 0) :
    Set.InjOn G.trianglesAt (↑H : Set (Fin n)) ∧
    ∀ v ∈ H, 0 < G.trianglesAt v := by
  let R := H.image G.trianglesAt
  let L := (List.finRange n).map G.trianglesAt
  have cov : (distinctValues L).toFinset ⊆ insert 0 R := by
    intro t ht
    have inL := (mem_distinctValues t L).mp (List.mem_toFinset.mp ht)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inL
    by_cases hv : v ∈ H
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
    · exact Finset.mem_insert.mpr (Or.inl (zero v hv))
  have cmp := Finset.card_le_card cov
  rw [List.toFinset_card_of_nodup (distinctValues_nodup L)] at cmp
  change triangleValueCount G ≤ _ at cmp
  have z := Finset.card_insert_le 0 R
  have cap : R.card ≤ H.card := Finset.card_image_le
  have full : R.card = H.card := by omega
  refine ⟨Finset.card_image_iff.mp full,?_⟩
  intro v hv
  by_contra none
  have eq : G.trianglesAt v = 0 := by omega
  have hR : 0 ∈ R := Finset.mem_image.mpr ⟨v,hv,eq⟩
  have ins := Finset.card_insert_of_mem hR
  omega

theorem supported (G : Graph n) (H : Finset (Fin n))
    (zero : ∀ v, v ∉ H → G.trianglesAt v = 0) (x : Fin n) : Supported G H x := by
  intro y z xy xz yz
  by_contra off
  have z0 := zero y off
  have yx := (G.symm y x).trans xy
  have xne : x ≠ z := by
    intro e
    subst z
    rw [G.loopless] at xz
    contradiction
  have hit : 0 < G.trianglesAt y := by
    unfold Graph.trianglesAt
    apply List.length_pos_iff_exists_mem.mpr
    rcases lt_or_gt_of_ne xne with lt|gt
    · refine ⟨z,List.mem_flatMap.mpr ⟨x,List.mem_finRange _,List.mem_filter.mpr
        ⟨List.mem_finRange _,?_⟩⟩⟩
      have l : x.val < z.val := lt
      simp [l,yx,yz,xz]
    · refine ⟨x,List.mem_flatMap.mpr ⟨z,List.mem_finRange _,List.mem_filter.mpr
        ⟨List.mem_finRange _,?_⟩⟩⟩
      have l : z.val < x.val := gt
      simp [l,yx,yz,(G.symm z x).trans xz]
  omega

theorem residualDegree (G : Graph n) (H : Finset (Fin n)) (s : Fin n)
    (hs : s ∈ H)
    (many : ∀ x ∈ H.erase s, 3 ≤ degreeOn G H x)
    (noCubic : ∀ x ∈ H.erase s, G.adj s x = true → degreeOn G H x ≠ 3) :
    ∀ x ∈ H.erase s, 3 ≤ degreeOn G (H.erase s) x := by
  intro x hx
  have floor := many x hx
  let N := H.filter (fun y => G.adj x y = true)
  have eq : ((H.erase s).filter (fun y => G.adj x y = true)) = N.erase s := by
    ext y
    simp [N,and_assoc]
  unfold degreeOn
  rw [eq]
  by_cases edge : G.adj s x = true
  · have strict := noCubic x hx edge
    have mem : s ∈ N := Finset.mem_filter.mpr ⟨hs,(G.symm x s).trans edge⟩
    rw [Finset.card_erase_of_mem mem]
    change 3 ≤ degreeOn G H x - 1
    omega
  · have off : s ∉ N := fun h => edge ((G.symm s x).trans (Finset.mem_filter.mp h).2)
    rw [Finset.erase_eq_of_notMem off]
    exact floor

#print axioms Formal384b.H12ZeroStructure.positiveRanks
#print axioms Formal384b.H12ZeroStructure.supported
#print axioms Formal384b.H12ZeroStructure.residualDegree
end Formal384b.H12ZeroStructure
