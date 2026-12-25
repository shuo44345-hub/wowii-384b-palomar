module

public import H12OneFrame

@[expose] public section

namespace Formal384b.H12One.Frame
open EdgeSplit (Cross Two)
open H11Rank (induced induced_degree degreeOn)
variable {n : Nat} {G : Graph n}

private theorem otherColor {i j : Bool} (ne : i ≠ j) : j = !i := by
  cases i <;> cases j <;> first | rfl | exact False.elim (ne rfl)

/-- Only the actual eleven vertices participate. Deleting all other
    edges before cut completion prevents the algorithm from counting a
    guard that is about to be omitted along with the original hub. -/
theorem completeOnK (F : Frame G)
    (seed : ∃ S : Finset (Fin n), S ⊆ F.K ∧ ∃ c : VertexSet n,
      F.e ∈ S ∧ F.a ∈ S ∧ c F.e = false ∧ c F.a = true ∧ ∀ j ∈ S, Two G S c j) :
    ∃ c : VertexSet n, c F.e = false ∧ c F.a = true ∧ ∀ j ∈ F.K, Two G F.K c j := by
  obtain ⟨S,sub,f,he,ha,fe,fa,guards⟩ := seed
  let I := induced G F.K
  let active : VertexSet n := fun u => decide (u ∈ F.K)
  let pins (j : Fin n) := if j ∈ S then some (f j) else none
  have act (u) (hu : u ∈ F.K) : active u = true := by simp [active,hu]
  have high (u : Fin n) (au : active u = true) (off : pins u = none) :
      3 ≤ I.degree u := by
    have uk : u ∈ F.K := of_decide_eq_true au
    have ne : u ≠ F.e := by
      intro e
      subst u
      simp [pins,he] at off
    rw [induced_degree G F.K u uk]
    exact F.floor u (Finset.mem_erase.mpr ⟨ne,uk⟩)
  have good (u : Fin n) (k : Bool) (_ : active u = true) (h : pins u = some k) :
      ∃ v w, v ≠ w ∧ I.adj u v = true ∧ I.adj u w = true ∧
        (active v = false ∨ pins v = some (!k)) ∧
        (active w = false ∨ pins w = some (!k)) := by
    have us : u ∈ S := by
      by_contra out
      simp [pins,out] at h
    have eq : f u = k := by simpa [pins,us] using h
    have opposite (v : Fin n) (hv : Cross G S f u v) : pins v = some (!k) := by
      rw [← eq]
      simp [pins,hv.1,otherColor hv.2.2]
    have edge (v : Fin n) (hv : Cross G S f u v) : I.adj u v = true := by
      simp [I,induced,sub us,sub hv.1,hv.2.1]
    obtain ⟨v,w,ne,hv,hw⟩ := guards u us
    exact ⟨v,w,ne,edge _ hv,edge _ hw,Or.inr (opposite _ hv),Or.inr (opposite _ hw)⟩
  obtain ⟨c,fixed,all⟩ := pinned_maxcut_completion I active pins high good
  refine ⟨c,fixed _ false (by simp [pins,he,fe]),fixed _ true (by simp [pins,ha,fa]),?_⟩
  intro u uk
  have cross (v : Fin n) (h : I.cutGuard active c u v = true) :
      Cross G F.K c u v := by
    obtain ⟨e,miss⟩ := Bool.and_eq_true_iff.mp h
    have vk : v ∈ F.K := by
      by_contra out
      simp [I,induced,out] at e
    refine ⟨vk,by simpa [I,induced,uk,vk] using e,?_⟩
    intro same
    simp [colorClass,act _ vk,same] at miss
  obtain ⟨v,w,ne,hv,hw⟩ := all u (act u uk)
  exact ⟨v,w,ne,cross v hv,cross w hw⟩

theorem ofSeed (F : Frame G)
    (seed : ∃ S : Finset (Fin n), S ⊆ F.K ∧ ∃ c : VertexSet n,
      F.e ∈ S ∧ F.a ∈ S ∧ c F.e = false ∧ c F.a = true ∧ ∀ j ∈ S, EdgeSplit.Two G S c j) :
    F.Target := by
  obtain ⟨c,ce,ca,cut⟩ := F.completeOnK seed
  have small : ∃ k, (F.K.filter (fun i => c i = k)).card ≤ 5 := by
    have eq := Finset.card_filter_add_card_filter_not (s := F.K) (fun i => c i = true)
    have flip : (F.K.filter (fun i => ¬ c i = true)) =
        (F.K.filter (fun i => c i = false)) := by
      ext i
      cases h : c i <;> simp [h]
    rw [flip,F.size] at eq
    by_cases t : (F.K.filter (fun i => c i = true)).card ≤ 5
    · exact ⟨true,t⟩
    exact ⟨false,by omega⟩
  obtain ⟨k,size⟩ := small
  let D := F.K.filter (fun i => c i = k)
  refine ⟨D,Finset.filter_subset _ _,size,?_,?_⟩
  · cases k with
    | false => exact Or.inr (Finset.mem_filter.mpr ⟨F.mem,ce⟩)
    | true => exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp F.left).2,ca⟩)
  intro u uk off
  have ne : c u ≠ k := fun h => off (Finset.mem_filter.mpr ⟨uk,h⟩)
  have hit (v : Fin n) (h : Cross G F.K c u v) : v ∈ D :=
    Finset.mem_filter.mpr ⟨h.1,(otherColor h.2.2).trans (otherColor ne).symm⟩
  obtain ⟨v,w,vw,hv,hw⟩ := cut u uk
  exact Finset.one_lt_card.mpr ⟨v,Finset.mem_filter.mpr ⟨hit v hv,hv.2.1⟩,
    w,Finset.mem_filter.mpr ⟨hit w hw,hw.2.1⟩,vw⟩

#print axioms Formal384b.H12One.Frame.completeOnK
#print axioms Formal384b.H12One.Frame.ofSeed
end Formal384b.H12One.Frame
