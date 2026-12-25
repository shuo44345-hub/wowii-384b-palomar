module

public import H11ReserveDec12

@[expose] public section

/-! Reserve without any triangle-support assumption.
    Colour all actual high vertices not touching the chosen low sites.
    Other low vertices are automatically retained, so can serve as guards. -/
namespace Formal384b.H11Reserve
open H11SinglePendant H11Rank
variable {n : Nat}

def touches (G : Graph n) (L : Finset (Fin n)) : Finset (Fin n) :=
  (actualHigh G).filter (fun v => ∃ t ∈ L, G.adj t v = true)

theorem lowReserve (G : Graph n) (L : Finset (Fin n))
    (low : ∀ t ∈ L, G.degree t ≤ 2)
    (ok : ∀ t ∈ L, Avoids G L t) (k : Nat)
    (slack : 2 * k + (touches G L).card ≤ G.highCount + 2 * L.card + 1) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n-k) ∧ gammaTwo G ≤ n-k := by
  let R := touches G L
  let W := actualHigh G \ R
  let H := Finset.univ \ L
  have sub : W ⊆ H := by
    intro v hv
    have hi := (memHigh G v).mp (Finset.mem_sdiff.mp hv).1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun vl => (by have := low v vl; omega)⟩
  have dis : Disjoint L H := Finset.disjoint_left.mpr
    (fun _ vl vh => (Finset.mem_sdiff.mp vh).2 vl)
  have no (v : Fin n) (vw : v ∈ W) (t : Fin n) (tv : G.adj t v = true) : t ∉ L := by
    intro tl
    obtain ⟨vh,nr⟩ := Finset.mem_sdiff.mp vw
    exact nr (Finset.mem_filter.mpr ⟨vh,t,tl,tv⟩)
  have high (v : Fin n) (vw : v ∈ W) : 3 ≤ degreeOn G H v := by
    have eq : (G.neighbors v).toFinset = H.filter (fun y => G.adj v y = true) := by
      ext t
      simp only [List.mem_toFinset,Graph.neighbors,List.mem_filter,List.mem_finRange,
        true_and,Finset.mem_filter]
      exact ⟨fun tv => ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        no v vw t ((G.symm _ _).trans tv)⟩,tv⟩,fun h => h.2⟩
    have nd : (G.neighbors v).Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
    rw [degreeOn,←eq,List.toFinset_card_of_nodup nd,← G.degree_eq_neighbors_length]
    exact (memHigh G v).mp (Finset.mem_sdiff.mp vw).1
  have guard (t : Fin n) (tl : t ∈ L) : Avoids G (L ∪ W) t := by
    obtain ⟨a,b,ab,ta,tb,al,bl⟩ := ok t tl
    exact ⟨a,b,ab,ta,tb,fun h => (Finset.mem_union.mp h).elim al
      (fun aw => no a aw t ta tl),fun h => (Finset.mem_union.mp h).elim bl
      (fun bw => no b bw t tb tl)⟩
  have roots : R ⊆ actualHigh G := Finset.filter_subset _ _
  have enough : 2*k ≤ 2*L.card + W.card + 1 := by
    rw [show W = actualHigh G \ R from rfl,Finset.card_sdiff_of_subset roots,actualHighCard]
    change 2*k + R.card ≤ _ at slack
    omega
  obtain ⟨T,om,size,gm⟩ := withReserve G H W L sub dis high guard k enough
  have co := cardinal_complement T
  exact ⟨⟨complement T,(omittable_complement_iff G T).mp om,by omega⟩,gm⟩

theorem independentLow (G : Graph n) (L : Finset (Fin n))
    (two : ∀ t ∈ L, G.degree t = 2)
    (ind : ∀ t ∈ L, ∀ v ∈ L, G.adj t v ≠ true)
    (slack : 2*((triangleValueCount G + 1)/2) + (touches G L).card ≤
      G.highCount + 2 * L.card + 1) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - (triangleValueCount G+1)/2) ∧
      gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  apply lowReserve G L (fun t tl => (two t tl).le) _ _ slack
  intro t tl
  obtain ⟨a,b,ab,ta,tb⟩ := two_vertices_of_cardinal (G.adj t) (two t tl).ge
  exact ⟨a,b,ab,ta,tb,fun al => ind t tl a al ta,fun bl => ind t tl b bl tb⟩

#print axioms lowReserve
#print axioms independentLow
end Formal384b.H11Reserve
