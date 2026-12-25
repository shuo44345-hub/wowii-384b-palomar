module

public import H384UpstreamMapDec12

@[expose] public section

/-! This bridge takes the labelled conjecture as an explicit argument.
All vertices of the upstream graph are used, with no new restrictions. -/
namespace Formal384b.Upstream
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}
variable (G : SimpleGraph α) [DecidableRel G.Adj] (e : Fin n ≃ α)

theorem label_triangles (i : Fin n) :
    (label G e).trianglesAt i = SimpleGraph.numTrianglesAtVertex G (e i) := by
  rw [label_pairs,SimpleGraph.numTrianglesAtVertex]
  refine Finset.card_bij (fun p _ => ({e i,e p.1,e p.2} : Finset α)) ?_ ?_ ?_
  · rintro ⟨j,k⟩ h
    have ad := ((pair_mem G e i j k).mp h).2
    exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ad),by simp⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ t eq
    obtain ⟨ab,ia,ib,_⟩ := (pair_mem G e i a b).mp h
    have cd := ((pair_mem G e i c d).mp t).1
    change ({e i,e a,e b} : Finset α) = {e i,e c,e d} at eq
    have a1 : e a ∈ ({e i,e c,e d} : Finset α) := by rw [← eq]; simp
    have b1 : e b ∈ ({e i,e c,e d} : Finset α) := by rw [← eq]; simp
    have ai : a ≠ i := fun h => ia.ne (congrArg e h.symm)
    have bi : b ≠ i := fun h => ib.ne (congrArg e h.symm)
    simp [ai,bi] at a1 b1
    rcases a1 with rfl|rfl <;> rcases b1 with rfl|rfl <;> first | rfl | omega
  · intro s hs
    obtain ⟨cl,mem⟩ := Finset.mem_filter.mp hs
    have clique := SimpleGraph.mem_cliqueFinset_iff.mp cl
    have two : (s.erase (e i)).card = 2 := by
      rw [Finset.card_erase_of_mem mem,clique.card_eq]
    obtain ⟨x,y,ne,pair⟩ := Finset.card_eq_two.mp two
    obtain ⟨j,rfl⟩ := e.surjective x
    obtain ⟨k,rfl⟩ := e.surjective y
    have tri : ({e i,e j,e k} : Finset α) = s := by
      change insert (e i) ({e j,e k} : Finset α) = s
      rw [← pair,Finset.insert_erase mem]
    have edges : G.Adj (e i) (e j) ∧ G.Adj (e i) (e k) ∧ G.Adj (e j) (e k) :=
      SimpleGraph.is3Clique_triple_iff.mp (by rw [tri]; exact clique)
    by_cases lt : j.val < k.val
    · exact ⟨(j,k),(pair_mem G e i j k).mpr ⟨lt,edges⟩,tri⟩
    · have gt : k.val < j.val := by
        have neq : j ≠ k := fun h => ne (congrArg e h)
        omega
      refine ⟨(k,j),(pair_mem G e i k j).mpr
        ⟨gt,edges.2.1,edges.1,edges.2.2.symm⟩,?_⟩
      change ({e i,e k,e j} : Finset α) = s
      rw [Finset.pair_comm (e k) (e j),tri]

theorem label_spectrum : triangleValueCount (label G e) = (triangleSpectrum G).card := by
  let L := (List.finRange n).map (label G e).trianglesAt
  have same : (distinctValues L).toFinset = triangleSpectrum G := by
    ext r
    rw [List.mem_toFinset,mem_distinctValues]
    simp only [L,List.mem_map,List.mem_finRange,true_and,triangleSpectrum,Finset.mem_image,
      Finset.mem_univ,label_triangles]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨e x,h⟩
    · rintro ⟨x,h⟩
      obtain ⟨i,rfl⟩ := e.surjective x
      exact ⟨i,h⟩
  change (distinctValues L).length = _
  rw [← List.toFinset_card_of_nodup (distinctValues_nodup L),same]

theorem ofLabelled (proof : Formal384b.Conjecture384b) : CandidateStatement.{u} := by
  intro β _ _ J _ con ord
  let f := (Fintype.equivFin β).symm
  obtain ⟨S,hs,quota⟩ := (target_iff_omittable (label J f)).mp
    (proof _ ord (label J f) (label_connected J f con))
  obtain ⟨U,hu,hc⟩ := label_omit J f S hs
  apply (proposed_bound_iff_omittable J).mpr
  refine ⟨U,hu,?_⟩
  rw [hc,← label_spectrum J f]
  exact quota

#print axioms label_triangles
#print axioms label_spectrum
#print axioms ofLabelled
end Formal384b.Upstream
