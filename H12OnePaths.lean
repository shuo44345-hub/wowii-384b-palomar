module

public import H12OneFrame

@[expose] public section

namespace Formal384b.H12One
open EdgeSplit
variable {n : Nat} {G : Graph n} {c d : VertexSet n}
  {a b r u v x y z t : Fin n} {S T P Q R : Finset (Fin n)}

theorem preWalk (p : Walk G r c S t) (off : x ∉ S) (xr : G.adj x r = true)
    (diff : c x ≠ c r) : Walk G x c (insert x S) t := by
  induction p with
  | start =>
    have rx : r ≠ x := (distinct xr).symm
    have swap : ({x,r} : Finset (Fin n)) = {r,x} := by ext i; simp [or_comm]
    rw [swap]
    exact .step .start (by simpa using rx) xr diff
  | @step S u v prior fresh edge ne ih =>
    have sub := Finset.subset_insert v S
    have vx : v ≠ x := fun eq => off (eq ▸ Finset.mem_insert_self v S)
    rw [Finset.insert_comm]
    exact .step (ih (fun h => off (sub h))) (by simp [fresh,vx]) edge ne

theorem reverseWalk (p : Walk G r c S t) : Walk G t c S r := by
  induction p with
  | start => exact .start
  | @step S u v prior fresh edge ne ih =>
    exact preWalk ih fresh ((G.symm _ _).trans edge) ne.symm

def Trail (G : Graph n) (r : Fin n) (S : Finset (Fin n)) (t : Fin n) :=
  ∃ c, Walk G r c S t

namespace Trail

theorem first (p : Trail G r S t) : r ∈ S := p.choose_spec.first
theorem last (p : Trail G r S t) : t ∈ S := p.choose_spec.last
theorem root (G : Graph n) (r : Fin n) : Trail G r {r} r := ⟨fun _ => true,.start⟩
theorem rev (p : Trail G r S t) : Trail G t S r := ⟨_,reverseWalk p.choose_spec⟩

theorem step (p : Trail G r S t) (fresh : x ∉ S) (edge : G.adj t x = true) :
    Trail G r (insert x S) x := by
  obtain ⟨d,h,_,_⟩ := p.choose_spec.extend fresh edge
  exact ⟨d,h⟩

theorem cat (p : Trail G r S t) (q : Trail G t T x)
    (sep : ∀ i ∈ T, i ∈ S → i = t) : Trail G r (S ∪ T) x := by
  obtain ⟨c,w⟩ := q
  induction w with
  | start => simpa [Finset.union_insert,Finset.insert_eq_of_mem p.last] using p
  | @step T u v prior fresh edge ne ih =>
    have miss : v ∉ S := fun vs => fresh ((sep v (Finset.mem_insert_self _ _) vs).symm ▸ prior.first)
    have old := ih (fun i h => sep i (Finset.mem_insert_of_mem h))
    rw [Finset.union_insert]
    exact old.step (by simp [fresh,miss]) edge

/-- A walk can be prolonged to a neighbor, shortening at a repeated vertex. -/
theorem more (p : Trail G r S t) (edge : G.adj t x = true) :
    ∃ T, T ⊆ insert x S ∧ Trail G r T x := by
  by_cases h : x ∈ S
  · obtain ⟨T,sub,q⟩ := p.choose_spec.toVertex h
    exact ⟨T,Finset.Subset.trans sub (Finset.subset_insert _ _),_,q⟩
  exact ⟨_,Finset.Subset.refl _,p.step h edge⟩

theorem touch (p : Trail G r S t) (hr : r ∈ P) :
    ∃ T x, T ⊆ S ∧ x ∈ P ∧ Trail G x T t ∧ ∀ i ∈ T, i ∈ P → i = x := by
  obtain ⟨c,w⟩ := p
  induction w with
  | start => exact ⟨_,_,Finset.Subset.refl _,hr,root _ _,fun _ h _ => Finset.mem_singleton.mp h⟩
  | @step S u v prior fresh edge ne ih =>
    by_cases h : v ∈ P
    · exact ⟨_,v,Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),h,
        root _ _,fun _ e _ => Finset.mem_singleton.mp e⟩
    obtain ⟨T,x,ts,hx,q,last⟩ := ih
    refine ⟨insert v T,x,Finset.insert_subset (Finset.mem_insert_self _ _)
      (Finset.Subset.trans ts (Finset.subset_insert _ _)),hx,
      q.step (fun k => fresh (ts k)) edge,?_⟩
    intro i hi ip
    exact last i ((Finset.mem_insert.mp hi).resolve_left (fun eq => h (eq ▸ ip))) ip

theorem bright (p : Trail G r S t) : ∃ c, Walk G r c S t ∧ c r = true := by
  obtain ⟨c,w⟩ := p
  by_cases h : c r = true
  · exact ⟨c,w,h⟩
  have flip : Walk G r (fun i => !(c i)) S t := by
    clear h
    induction w with
    | start => exact .start
    | @step S u v prior fresh edge ne ih =>
      refine .step ih fresh edge ?_
      change (!(c u)) ≠ (!(c v))
      cases h1 : c u <;> cases h2 : c v <;> simp_all
  exact ⟨_,flip,by simp [Bool.eq_false_iff.mpr h]⟩

end Trail

/-- Disjoint paths from the two terminals to an ordered pair. -/
def Link (G : Graph n) (R : Finset (Fin n)) (a b x y : Fin n) :=
  ∃ S T, S ⊆ R ∧ T ⊆ R ∧ Trail G a S x ∧ Trail G b T y ∧ ∀ i ∈ S, i ∉ T

def Pair (G : Graph n) (R : Finset (Fin n)) (a b x y : Fin n) :=
  Link G R a b x y ∨ Link G R b a x y

theorem Link.back (p : Link G R a b x y) : Link G R b a y x := by
  obtain ⟨S,T,s,t,h,k,j⟩ := p
  exact ⟨T,S,t,s,k,h,fun i it is' => j i is' it⟩

theorem Link.lift (p : Link G S a b x y) (sub : S ⊆ R) : Link G R a b x y := by
  obtain ⟨P,Q,h,k,l,m,j⟩ := p
  exact ⟨P,Q,Finset.Subset.trans h sub,Finset.Subset.trans k sub,l,m,j⟩

theorem Pair.lift (p : Pair G S a b x y) (sub : S ⊆ R) : Pair G R a b x y :=
  p.imp (fun h => h.lift sub) (fun h => h.lift sub)

theorem Pair.flip (p : Pair G R a b x y) : Pair G R a b y x :=
  p.elim (fun h => Or.inr h.back) (fun h => Or.inl h.back)

theorem Link.slide (p : Link G P a b x y) (q : Trail G y T z)
    (sep : ∀ i ∈ T, i ∈ P → i = y) (hp : P ⊆ R) (ht : T ⊆ R) :
    Link G R a b x z := by
  obtain ⟨A,B,aa,bb,pa,pb,ab⟩ := p
  refine ⟨A,B ∪ T,Finset.Subset.trans aa hp,
    Finset.union_subset (Finset.Subset.trans bb hp) ht,pa,
    pb.cat q (fun i it ib => sep i it (bb ib)),?_⟩
  intro i ia h
  rcases Finset.mem_union.mp h with ib|it
  · exact ab i ia ib
  exact ab i ia ((sep i it (aa ia)).symm ▸ pb.last)

theorem Pair.slide (p : Pair G P a b x y) (q : Trail G y T z)
    (sep : ∀ i ∈ T, i ∈ P → i = y) (hp : P ⊆ R) (ht : T ⊆ R) :
    Pair G R a b x z :=
  p.imp (fun h => h.slide q sep hp ht) (fun h => h.slide q sep hp ht)

theorem Link.push (p : Link G S a b x y) (off : t ∉ S) (edge : G.adj b t = true) :
    Link G (insert t S) a t x y := by
  obtain ⟨A,B,aa,bb,pa,pb,ab⟩ := p
  refine ⟨A,insert t B,Finset.Subset.trans aa (Finset.subset_insert _ _),
    Finset.insert_subset (Finset.mem_insert_self _ _)
      (Finset.Subset.trans bb (Finset.subset_insert _ _)),
    pa,(pb.rev.step (fun h => off (bb h)) edge).rev,?_⟩
  intro i ia h
  exact ab i ia ((Finset.mem_insert.mp h).resolve_left (fun eq => off (eq ▸ aa ia)))

theorem trailPair (p : Trail G a S b) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    Pair G S a b x y := by
  obtain ⟨c,w⟩ := p
  induction w with
  | start =>
    exact False.elim (ne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))
  | @step S u v prior fresh edge d ih =>
    have last (i : Fin n) (hi : i ∈ S) : Link G (insert v S) a v i v := by
      obtain ⟨T,ts,p⟩ := prior.toVertex hi
      refine ⟨T,{v},Finset.Subset.trans ts (Finset.subset_insert _ _),
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),⟨_,p⟩,
        Trail.root _ _,?_⟩
      intro k kt kv
      exact fresh ((Finset.mem_singleton.mp kv) ▸ ts kt)
    by_cases vx : x = v
    · subst x
      exact Or.inr (last y ((Finset.mem_insert.mp hy).resolve_left ne.symm)).back
    by_cases vy : y = v
    · subst y
      exact Or.inl (last x ((Finset.mem_insert.mp hx).resolve_left ne))
    rcases ih ((Finset.mem_insert.mp hx).resolve_left vx)
      ((Finset.mem_insert.mp hy).resolve_left vy) with l|l
    · exact Or.inl (l.push fresh edge)
    exact Or.inr (l.back.push fresh edge).back

#print axioms Formal384b.H12One.trailPair
end Formal384b.H12One
