module

public import H12TrimRegular

@[expose] public section

namespace Formal384b.H12Trim
open H12RealRank (relabel)
open H11Rank (degreeOn)
variable {n m : Nat}

theorem enumerated (H : Finset (Fin n)) (size : H.card = m) :
    ∃ r : Fin m ↪ Fin n, ∀ y, y ∈ H ↔ ∃ i, r i = y := by
  let e := (Finset.equivFinOfCardEq size).symm
  let r : Fin m ↪ Fin n := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨r,?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨i,hi⟩ := e.surjective ⟨y,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property

theorem projectDegree (G : Graph n) (H : Finset (Fin n)) (r : Fin m ↪ Fin n)
    (all : ∀ y, y ∈ H ↔ ∃ i, r i = y) (x : Fin m) :
    (relabel G r).degree x = degreeOn G H (r x) := by
  rw [EdgeSplit.degreeEq]
  unfold degreeOn
  apply Finset.card_bij (fun i _ => r i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(all _).mpr ⟨i,rfl⟩,(Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => r.injective h
  · intro y hy
    obtain ⟨yh,edge⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,rfl⟩ := (all y).mp yh
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩,rfl⟩

theorem fullSpectrum (G : Graph m) (inj : Function.Injective G.trianglesAt) :
    triangleValueCount G = m := by
  let L := (List.finRange m).map G.trianglesAt
  have eq : (distinctValues L).toFinset = Finset.univ.image G.trianglesAt := by
    ext t
    rw [List.mem_toFinset,mem_distinctValues]
    simp [L]
  change (distinctValues L).length = m
  rw [← List.toFinset_card_of_nodup (distinctValues_nodup L),eq,
    Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

/-- A seven-omission witness on a relabelled subgraph lifts by the
    genuine embedding. No guard ever has to be invented outside it. -/
theorem pullSeven (G : Graph n) (B : Graph 13) (r : Fin 13 ↪ Fin n)
    (sub : ∀ i j, B.adj i j = true → G.adj (r i) (r j) = true)
    (d : ∃ D : VertexSet 13, TwoDominating B D ∧ cardinal D = 6) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  obtain ⟨D,td,six⟩ := d
  let X := complement D
  have ok : Omittable B X := (twoDominating_complement_iff B D).mp td
  have seven : cardinal X = 7 := by
    have c := cardinal_complement D
    change cardinal D + cardinal X = 13 at c
    omega
  let J := (List.finRange 13).filter X
  let M := J.toFinset.map r
  let O : VertexSet n := fun v => decide (v ∈ M)
  have mapped (i) : r i ∈ M ↔ X i = true := by
    change r i ∈ J.toFinset.map r ↔ _
    rw [Finset.mem_map']
    simp [J]
  have size : cardinal O = 7 := by
    let L := (List.finRange n).filter O
    have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
    have jd : J.Nodup := List.filter_sublist.nodup (List.nodup_finRange 13)
    have same : L.toFinset = M := by ext y; simp [L,O]
    change L.length = 7
    rw [← List.toFinset_card_of_nodup nd,same]
    exact (Finset.card_map r).trans ((List.toFinset_card_of_nodup jd).trans seven)
  have om : Omittable G O := by
    intro x hx
    have xm : x ∈ M := of_decide_eq_true hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp xm
    obtain ⟨u,v,ne,a,b,c,e⟩ := ok i ((mapped _).mp xm)
    exact ⟨r u,r v,fun h => ne (r.injective h),sub _ _ a,sub _ _ b,
      by simp [O,mapped,c],by simp [O,mapped,e]⟩
  have comp := cardinal_complement O
  have best := (gammaTwo_spec G).2 _ ((omittable_complement_iff G _).mp om)
  exact ⟨O,om,size,by omega⟩

#print axioms Formal384b.H12Trim.enumerated
#print axioms Formal384b.H12Trim.projectDegree
#print axioms Formal384b.H12Trim.fullSpectrum
#print axioms Formal384b.H12Trim.pullSeven
end Formal384b.H12Trim
