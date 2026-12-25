module

public import HAnyEarChargeDec12

@[expose] public section

namespace Formal384b.FreeEar
open H11SinglePendant (actualHigh actualHighCard memHigh edgeNe)
open H11Carry (EarAt)
open H11Strict (Nodes fragile fragIn)
set_option maxHeartbeats 240000
variable {n : Nat} {G : Graph n} {U A B : Nodes n} {t x y : Fin n}

/-- At most three of the high points can have rank at most three. -/
theorem three_slots (G : Graph n) (q : G.highCount + 1 ≤ triangleValueCount G) :
    ((actualHigh G).filter (fun v => G.trianglesAt v ≤ 3)).card ≤ 3 := by
  let K := (actualHigh G).filter (fun v => ¬ G.trianglesAt v ≤ 3)
  let L := (List.finRange n).map G.trianglesAt
  have cover : (distinctValues L).toFinset ⊆ Finset.range 4 ∪ K.image G.trianglesAt := by
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ((mem_distinctValues r L).mp (List.mem_toFinset.mp hr))
    by_cases low : G.trianglesAt v ≤ 3
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr (by omega)))
    have big : 3 ≤ G.degree v := by
      by_contra no
      have triangle := G.two_mul_trianglesAt_le_degree_product v
      have small := Nat.mul_le_mul (show G.degree v ≤ 2 by omega) (show G.degree v-1 ≤ 1 by omega)
      omega
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨v,Finset.mem_filter.mpr ⟨(memHigh G _).mpr big,low⟩,rfl⟩))
  have cap := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup (distinctValues_nodup L),Finset.card_range] at cap
  change triangleValueCount G ≤ _ at cap
  have count : (K.image G.trianglesAt).card ≤ K.card := Finset.card_image_le
  have sum := Finset.card_filter_add_card_filter_not (s := actualHigh G) (fun v => G.trianglesAt v ≤ 3)
  change _ + K.card = _ at sum
  rw [actualHighCard] at sum
  omega

theorem count_insert (G : Graph n) (v : Fin n) (S : Nodes n) (off : v ∉ S) :
    ((insert v S).filter (fun w => G.trianglesAt w ≤ 3)).card =
    (S.filter (fun w => G.trianglesAt w ≤ 3)).card + (if G.trianglesAt v ≤ 3 then 1 else 0) := by
  have out : v ∉ S.filter (fun w => G.trianglesAt w ≤ 3) := fun h => off (Finset.mem_filter.mp h).1
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem out
  · rfl

namespace Frame
variable (F : Frame G U t x y)
include F

theorem conflict (C : Pair G A B) (cover : A ∪ B = U)
    (left : Shut G A t x y) (right : Shut G B t y x) : False := by
  have bound := three_slots G F.q.ge
  have out : x ∉ insert y U := by simp [F.xy,F.xo]
  rw [F.roster,count_insert G x _ out,count_insert G y _ F.yo] at bound
  have sub : fragile G A ∪ fragile G B ⊆ U.filter (fun v => G.trianglesAt v ≤ 3) := by
    intro v hv
    rw [← cover]
    rcases Finset.mem_union.mp hv with va | vb
    · exact Finset.mem_filter.mpr ⟨C.leftIn (fragIn G A va),(C.shape v va).2.2.2⟩
    · exact Finset.mem_filter.mpr ⟨C.rightIn (fragIn G B vb),(C.swap.shape v vb).2.2.2⟩
  have count := Finset.card_le_card sub
  rw [C.joint] at count
  have leftPaid := F.charge C cover left right
  have rightPaid := F.swap.charge C.swap ((Finset.union_comm _ _).trans cover) right left
  omega

theorem impossible : False := by
  obtain ⟨A,B,cover,C⟩ := build (fun v vu => F.rank v (F.sub vu)) F.short
  rcases F.shuts C cover with ax | ay
  · rcases F.shuts C.swap ((Finset.union_comm _ _).trans cover) with bx | by'
    · exact F.noDouble C.apart ax bx
    exact F.conflict C cover ax by'
  · rcases F.shuts C.swap ((Finset.union_comm _ _).trans cover) with bx | by'
    · exact F.swap.conflict C cover ay bx
    exact F.swap.noDouble C.apart ay by'

end Frame

/-- All orders. The high vertices may include a repeated triangle rank. -/
theorem ordinary (G : Graph n) (q : triangleValueCount G = G.highCount + 1)
    (rank : ∀ v ∈ actualHigh G, 2 ≤ G.trianglesAt v) (ear : EarAt G t x y) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  by_contra bad
  let U := ((actualHigh G).erase x).erase y
  have xh := (memHigh G x).mpr ear.2.1
  have yh := (memHigh G y).mpr ear.2.2.1
  have ne := edgeNe G ear.2.2.2.2.2
  have ye : y ∈ (actualHigh G).erase x := Finset.mem_erase.mpr ⟨Ne.symm ne,yh⟩
  have cover : actualHigh G = insert x (insert y U) := by
    unfold U
    rw [Finset.insert_erase ye,Finset.insert_erase xh]
  exact (show Frame G U t x y from
    ⟨ear,bad,q,cover,by simp [U],by simp [U],rank⟩).impossible

#print axioms three_slots
#print axioms Frame.conflict
#print axioms ordinary
end Formal384b.FreeEar
