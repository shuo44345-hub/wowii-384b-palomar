module

public import H12PathSeparation

@[expose] public section

/- Extend the pinned seed by a maximum cut. The graph may have ANY
   number of vertices. No SAT instance, atom encoding or data table. -/
namespace Formal384b.EdgeSplit
variable {n : Nat} {G : Graph n} {a b x y : Fin n}

theorem degreeEq (G : Graph n) (u : Fin n) :
    G.degree u = (Finset.univ.filter (fun i => G.adj u i = true)).card := by
  let l := (List.finRange n).filter (G.adj u)
  have nd : l.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have e : l.toFinset = Finset.univ.filter (fun i => G.adj u i = true) := by
    ext i
    simp [l]
  rw [← e,List.toFinset_card_of_nodup nd]
  rfl

private theorem other {i j : Bool} (h : i ≠ j) : j = !i := by
  cases i <;> cases j <;> first | rfl | exact False.elim (h rfl)

theorem complete (mn : Floor G) (seed : Seed G a b) :
    ∃ c : VertexSet n, c a = false ∧ c b = true ∧ ∀ j, Two G Finset.univ c j := by
  obtain ⟨S,f,ha,hb,fa,fb,guards⟩ := seed
  let pins (j : Fin n) := if j ∈ S then some (f j) else none
  let active : VertexSet n := fun _ => true
  have high (u : Fin n) (_ : active u = true) (_ : pins u = none) :
      3 ≤ G.degree u := by rw [degreeEq]; exact mn u
  have good (u : Fin n) (k : Bool) (_ : active u = true) (h : pins u = some k) :
      ∃ v w, v ≠ w ∧ G.adj u v = true ∧ G.adj u w = true ∧
        (active v = false ∨ pins v = some (!k)) ∧
        (active w = false ∨ pins w = some (!k)) := by
    have hu : u ∈ S := by
      by_contra out
      simp [pins,out] at h
    have eq : f u = k := by simpa [pins,hu] using h
    have opp (i : Fin n) (hi : Cross G S f u i) : pins i = some (!k) := by
      rw [← eq]
      simp [pins,hi.1,other hi.2.2]
    obtain ⟨v,w,ne,hv,hw⟩ := guards u hu
    exact ⟨v,w,ne,hv.2.1,hw.2.1,Or.inr (opp v hv),Or.inr (opp w hw)⟩
  obtain ⟨c,fixc,all⟩ := pinned_maxcut_completion G active pins high good
  refine ⟨c,fixc a false (by simp [pins,ha,fa]),fixc b true (by simp [pins,hb,fb]),?_⟩
  intro u
  have cross (i : Fin n) (h : G.cutGuard active c u i = true) :
      Cross G Finset.univ c u i := by
    obtain ⟨e,miss⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨Finset.mem_univ _,e,?_⟩
    intro same
    simp [colorClass,active,same] at miss
  obtain ⟨v,w,ne,hv,hw⟩ := all u rfl
  exact ⟨v,w,ne,cross v hv,cross w hw⟩

/-- In a graph of minimum degree at least three, an edge can be
    separated in a spanning bipartite subgraph of minimum degree two
    if either endpoint has a triangle avoiding the opposite endpoint. -/
theorem splitTriangleEdge (G : Graph n) (a b x y : Fin n)
    (mn : ∀ u, 3 ≤ G.degree u) (ab : G.adj a b = true) (ax : G.adj a x = true)
    (ay : G.adj a y = true) (xy : G.adj x y = true) (xb : x ≠ b) (yb : y ≠ b) :
    ∃ c : VertexSet n, c a = false ∧ c b = true ∧ ∀ u, Two G Finset.univ c u := by
  have floorG : Floor G := fun u => by rw [← degreeEq]; exact mn u
  exact complete floorG (triangleSeed floorG ab ax ay xy xb yb)

theorem smallSide (c : VertexSet n) :
    ∃ k, 2 * (Finset.univ.filter (fun i => c i = k)).card ≤ n := by
  have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c i = true)
  have flip : (Finset.univ.filter (fun i => ¬ c i = true)) =
      (Finset.univ.filter (fun i => c i = false)) := by
    ext i
    cases h : c i <;> simp [h]
  rw [flip,Finset.card_univ,Fintype.card_fin] at eq
  by_cases ok : 2 * (Finset.univ.filter (fun i => c i = true)).card ≤ n
  · exact ⟨true,ok⟩
  exact ⟨false,by omega⟩

/-- The smaller side always contains an endpoint of ab. -/
theorem coverTriangleEdge (G : Graph n) (a b x y : Fin n)
    (mn : ∀ u, 3 ≤ G.degree u) (ab : G.adj a b = true) (ax : G.adj a x = true)
    (ay : G.adj a y = true) (xy : G.adj x y = true) (xb : x ≠ b) (yb : y ≠ b) :
    ∃ D : Finset (Fin n), 2 * D.card ≤ n ∧ (a ∈ D ∨ b ∈ D) ∧
      ∀ u, u ∉ D → ∃ v ∈ D, ∃ w ∈ D, v ≠ w ∧ G.adj u v = true ∧ G.adj u w = true := by
  obtain ⟨c,ca,cb,cut⟩ := splitTriangleEdge G a b x y mn ab ax ay xy xb yb
  obtain ⟨k,small⟩ := smallSide c
  let D := Finset.univ.filter (fun i => c i = k)
  refine ⟨D,small,?_,?_⟩
  · cases k with
    | false => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ca⟩)
    | true => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cb⟩)
  intro u out
  have ne : c u ≠ k := fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hit (i : Fin n) (h : Cross G Finset.univ c u i) : i ∈ D :=
    Finset.mem_filter.mpr ⟨h.1,(other h.2.2).trans (other ne).symm⟩
  obtain ⟨v,w,vw,hv,hw⟩ := cut u
  exact ⟨v,hit _ hv,w,hit _ hw,vw,hv.2.1,hw.2.1⟩

#print axioms splitTriangleEdge
#print axioms coverTriangleEdge
end Formal384b.EdgeSplit