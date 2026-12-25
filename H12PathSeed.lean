module

public import Formal384b.MaxCut
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/- Alternating simple paths, recorded by their support, root and last vertex.
   A prefix ending at the later of any two named vertices retains both. -/
namespace Formal384b.EdgeSplit
variable {n : Nat} {G : Graph n} {c d : VertexSet n}
  {r t u v w x y : Fin n} {S T : Finset (Fin n)}

def Cross (G : Graph n) (S : Finset (Fin n)) (c : VertexSet n) (u v : Fin n) : Prop :=
  v ∈ S ∧ G.adj u v = true ∧ c u ≠ c v

def Two (G : Graph n) (S : Finset (Fin n)) (c : VertexSet n) (u : Fin n) : Prop :=
  ∃ v w, v ≠ w ∧ Cross G S c u v ∧ Cross G S c u w

theorem Cross.larger (h : Cross G S c u v) (sub : S ⊆ T) : Cross G T c u v :=
  ⟨sub h.1,h.2⟩

theorem Cross.change (h : Cross G S c u v) (hu : u ∈ S) (sub : S ⊆ T)
    (same : ∀ j ∈ S, d j = c j) : Cross G T d u v :=
  ⟨sub h.1,h.2.1,by rw [same u hu,same v h.1]; exact h.2.2⟩

theorem Two.change (h : Two G S c u) (hu : u ∈ S) (sub : S ⊆ T)
    (same : ∀ j ∈ S, d j = c j) : Two G T d u := by
  obtain ⟨v,w,ne,hv,hw⟩ := h
  exact ⟨v,w,ne,hv.change hu sub same,hw.change hu sub same⟩

theorem distinct (h : G.adj u v = true) : u ≠ v := by
  intro eq; subst v
  rw [G.loopless] at h
  contradiction

inductive Walk (G : Graph n) (r : Fin n) (c : VertexSet n) : Finset (Fin n) → Fin n → Prop
  | start : Walk G r c {r} r
  | step {S : Finset (Fin n)} {u v : Fin n} (prior : Walk G r c S u)
      (fresh : v ∉ S) (edge : G.adj u v = true) (diff : c u ≠ c v) :
      Walk G r c (insert v S) v

namespace Walk

theorem first (p : Walk G r c S t) : r ∈ S := by
  induction p with
  | start => simp
  | step _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

theorem last (p : Walk G r c S t) : t ∈ S := by
  cases p with
  | start => simp
  | step => exact Finset.mem_insert_self _ _

theorem recolor (p : Walk G r c S t) (same : ∀ i ∈ S, d i = c i) : Walk G r d S t := by
  induction p with
  | start => exact .start
  | @step S u v prior fresh edge diff ih =>
    apply Walk.step (ih (fun i h => same i (Finset.mem_insert_of_mem h))) fresh edge
    rw [same u (Finset.mem_insert_of_mem prior.last),same v (Finset.mem_insert_self _ _)]
    exact diff

theorem extend (p : Walk G r c S t) (fresh : v ∉ S) (edge : G.adj t v = true) :
    ∃ d, Walk G r d (insert v S) v ∧ (∀ i ∈ S, d i = c i) ∧ d v = !(c t) := by
  let d : VertexSet n := fun i => if i = v then !(c t) else c i
  have same (i : Fin n) (hi : i ∈ S) : d i = c i := by
    have ne : i ≠ v := fun e => fresh (e ▸ hi)
    simp [d,ne]
  have endval : d v = !(c t) := by simp [d]
  refine ⟨d,.step (p.recolor same) fresh edge ?_,same,endval⟩
  rw [same t p.last,endval]
  cases c t <;> decide

theorem toFirst (p : Walk G r c S t) (ne : t ≠ r) : ∃ i, Cross G S c r i := by
  induction p with
  | start => exact False.elim (ne rfl)
  | @step S u v prior _ edge diff ih =>
    by_cases eq : u = r
    · subst u
      exact ⟨v,Finset.mem_insert_self _ _,edge,diff⟩
    obtain ⟨i,ok⟩ := ih eq
    exact ⟨i,ok.larger (Finset.subset_insert _ _)⟩

theorem toLast (p : Walk G r c S t) (ne : t ≠ r) : ∃ i, Cross G S c t i := by
  cases p with
  | start => exact False.elim (ne rfl)
  | @step S u v prior _ edge diff =>
    exact ⟨u,Finset.mem_insert_of_mem prior.last,(G.symm _ _).trans edge,diff.symm⟩

theorem interior (p : Walk G r c S t) (mem : x ∈ S) (nr : x ≠ r) (nt : x ≠ t) :
    Two G S c x := by
  induction p with
  | start => exact False.elim (nr (Finset.mem_singleton.mp mem))
  | @step S u v prior fresh edge diff ih =>
    have old : x ∈ S := (Finset.mem_insert.mp mem).resolve_left nt
    by_cases eq : x = u
    · subst u
      obtain ⟨i,ok⟩ := prior.toLast nr
      exact ⟨i,v,fun h => fresh (h ▸ ok.1),ok.larger (Finset.subset_insert _ _),
        Finset.mem_insert_self _ _,edge,diff⟩
    exact (ih old eq).change old (Finset.subset_insert _ _) (fun _ _ => rfl)

theorem pairPrefix (p : Walk G r c S t) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ T u, T ⊆ S ∧ Walk G r c T u ∧ x ∈ T ∧ y ∈ T ∧ (u = x ∨ u = y) := by
  induction p with
  | start =>
    exact ⟨_,_,Finset.Subset.refl _,.start,hx,hy,Or.inl (Finset.mem_singleton.mp hx).symm⟩
  | @step S u v prior fresh edge diff ih =>
    by_cases e : v = x ∨ v = y
    · exact ⟨_,_,Finset.Subset.refl _,.step prior fresh edge diff,hx,hy,e⟩
    have h1 := (Finset.mem_insert.mp hx).resolve_left (fun h => e (Or.inl h.symm))
    have h2 := (Finset.mem_insert.mp hy).resolve_left (fun h => e (Or.inr h.symm))
    obtain ⟨T,i,sub,w,mx,my,f⟩ := ih h1 h2
    exact ⟨T,i,Finset.Subset.trans sub (Finset.subset_insert _ _),w,mx,my,f⟩

theorem toVertex (p : Walk G r c S t) (hx : x ∈ S) :
    ∃ T, T ⊆ S ∧ Walk G r c T x := by
  obtain ⟨T,u,sub,w,_,_,e⟩ := p.pairPrefix hx hx
  have eq := e.elim id id
  subst u
  exact ⟨T,sub,w⟩

theorem removeLast (p : Walk G r c S t) (ne : t ≠ r) :
    ∃ T u, T ⊆ S ∧ Walk G r c T u ∧ t ∉ T ∧ ∀ i ∈ S, i ≠ t → i ∈ T := by
  cases p with
  | start => exact False.elim (ne rfl)
  | @step S u v prior fresh edge diff =>
    exact ⟨S,u,Finset.subset_insert _ _,prior,fresh,
      fun i hi e => (Finset.mem_insert.mp hi).resolve_left e⟩

end Walk
end Formal384b.EdgeSplit