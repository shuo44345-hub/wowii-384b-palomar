module

public import H12OnePaths

@[expose] public section

namespace Formal384b.H12One
open EdgeSplit
variable {n : Nat} {G : Graph n} {c d : VertexSet n}
  {a b r u x y z : Fin n} {S T P J : Finset (Fin n)}

def Even (G : Graph n) (J : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∃ S, S ⊆ J ∧ ∃ c, Walk G a c S b ∧ c a = true ∧ c b = true

theorem Even.rev (p : Even G J a b) : Even G J b a := by
  obtain ⟨U,uj,f,w,h,k⟩ := p
  exact ⟨U,uj,f,reverseWalk w,k,h⟩

theorem weld (p : Walk G a c S x) (q : Walk G y c T b) (xy : G.adj x y = true)
    (diff : c x ≠ c y) (sep : ∀ i ∈ S, i ∉ T) : Walk G a c (S ∪ T) b := by
  induction q with
  | start =>
    rw [Finset.union_comm,Finset.singleton_union]
    exact .step p (fun h => sep _ h (Finset.mem_singleton_self _)) xy diff
  | @step T u v prior fresh edge ne ih =>
    have mm : v ∉ S := fun vs => sep _ vs (Finset.mem_insert_self _ _)
    rw [Finset.union_insert]
    exact .step (ih (fun i h k => sep _ h (Finset.mem_insert_of_mem k)))
      (by simp [fresh,mm]) edge ne

theorem forced (no : ¬ Even G J a b)
    (p : Walk G a c S x) (q : Walk G b d T y)
    (sj : S ⊆ J) (tj : T ⊆ J) (sep : ∀ i ∈ S, i ∉ T)
    (ca : c a = true) (db : d b = true) (xy : G.adj x y = true) : c x = d y := by
  by_contra ne
  let f : VertexSet n := fun i => if i ∈ S then c i else d i
  have fs (i : Fin n) (is' : i ∈ S) : f i = c i := by simp [f,is']
  have ft (i : Fin n) (it : i ∈ T) : f i = d i := by
    have out : i ∉ S := fun m => sep i m it
    simp [f,out]
  have diff : f x ≠ f y := by rw [fs _ p.last,ft _ q.last]; exact ne
  exact no ⟨S ∪ T,Finset.union_subset sj tj,f,weld (p.recolor fs)
    (reverseWalk (q.recolor ft)) xy diff sep,(fs _ p.first).trans ca,(ft _ q.first).trans db⟩

theorem beforeEnd (p : Walk G a c S x) (zs : z ∈ S) (ne : z ≠ x) :
    ∃ P, P ⊆ S ∧ Walk G a c P z ∧ x ∉ P := by
  cases p with
  | start => exact False.elim (ne (Finset.mem_singleton.mp zs))
  | @step T u v prior fresh _ _ =>
    obtain ⟨P,pt,h⟩ := prior.toVertex ((Finset.mem_insert.mp zs).resolve_left ne)
    exact ⟨P,Finset.Subset.trans pt (Finset.subset_insert _ _),h,fun m => fresh (pt m)⟩

/-- A triangle supported on the first path could be traversed either
    through the first endpoint or directly to the second. -/
theorem noInside (no : ¬ Even G J a b)
    (p : Walk G a c S x) (q : Walk G b d T y)
    (sj : S ⊆ J) (tj : T ⊆ J) (sep : ∀ i ∈ S, i ∉ T)
    (ca : c a = true) (db : d b = true) (xy : G.adj x y = true)
    (xz : G.adj x z = true) (yz : G.adj y z = true) (zs : z ∈ S) : False := by
  obtain ⟨U,us,pre,out⟩ := beforeEnd p zs (distinct xz).symm
  have zy := (G.symm z y).trans yz
  have same := forced no pre q (Finset.Subset.trans us sj) tj (fun i h => sep i (us h)) ca db zy
  obtain ⟨f,ext,old,last⟩ := pre.extend out ((G.symm z x).trans xz)
  have sub : insert x U ⊆ S := Finset.insert_subset p.last us
  have dif := forced no ext q (Finset.Subset.trans sub sj) tj
    (fun i h => sep i (sub h)) ((old _ pre.first).trans ca) db xy
  rw [last,same] at dif
  cases h : d y <;> simp [h] at dif

theorem Link.noTriangle (l : Link G P a b x y) (pj : P ⊆ J)
    (no : ¬ Even G J a b) (xy : G.adj x y = true)
    (zj : z ∈ J) (xz : G.adj x z = true) (yz : G.adj y z = true) : False := by
  obtain ⟨S,T,sp,tp,pa,pb,sep⟩ := l
  have sj := Finset.Subset.trans sp pj
  have tj := Finset.Subset.trans tp pj
  obtain ⟨c,p,ca⟩ := pa.bright
  obtain ⟨d,q,db⟩ := pb.bright
  by_cases zs : z ∈ S
  · exact noInside no p q sj tj sep ca db xy xz yz zs
  by_cases zt : z ∈ T
  · exact noInside (fun h => no h.rev) q p tj sj (fun i it is' => sep i is' it)
      db ca ((G.symm _ _).trans xy) yz xz zt
  have same := forced no p q sj tj sep ca db xy
  obtain ⟨f,ext,old,last⟩ := p.extend zs xz
  have apart : ∀ i ∈ insert z S, i ∉ T := by
    intro i hi
    rcases Finset.mem_insert.mp hi with e|h
    · subst i; exact zt
    exact sep i h
  have dif := forced no ext q (Finset.insert_subset zj sj) tj apart
    ((old _ p.first).trans ca) db ((G.symm _ _).trans yz)
  rw [last,same] at dif
  cases h : d y <;> simp [h] at dif

theorem Pair.noTriangle (l : Pair G P a b x y) (pj : P ⊆ J)
    (no : ¬ Even G J a b) (xy : G.adj x y = true)
    (zj : z ∈ J) (xz : G.adj x z = true) (yz : G.adj y z = true) : False := by
  rcases l with p|p
  · exact p.noTriangle pj no xy zj xz yz
  exact p.noTriangle pj (fun h => no h.rev) xy zj xz yz

theorem noCommon (no : ¬ Even G J a b) (aj : a ∈ J) (bj : b ∈ J) (ne : a ≠ b)
    (xj : x ∈ J) (ax : G.adj a x = true) (bx : G.adj b x = true) : False := by
  have left : Walk G a (fun _ => true) {a} a := .start
  obtain ⟨f,p,old,last⟩ := left.extend (by simpa using (distinct ax).symm) ax
  obtain ⟨g,q,same,h⟩ := p.extend (by simp [distinct bx,ne.symm]) ((G.symm x b).trans bx)
  exact no ⟨_,Finset.insert_subset bj (Finset.insert_subset xj
    (Finset.singleton_subset_iff.mpr aj)),g,q,(same _ p.first).trans (old _ left.first),
    by simp [h,last]⟩

#print axioms Formal384b.H12One.Pair.noTriangle
end Formal384b.H12One
