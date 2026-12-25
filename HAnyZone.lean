module

public import HAnyPaid

@[expose] public section

/- The two-cubic fork, arbitrary order. The mark s is retained.
   Every marked pin needs one opposite neighbor, every other pin two.
   A sprout guarantees a crossing at its root avoiding one reserved site;
   its other pins already meet the full requirement. -/
namespace Formal384b.HubFork
open EdgeSplit (Walk Cross Two Arm distinct)
open H11Rank (degreeOn)
open H12Two (neigh sizeNeigh)
variable {n : Nat} {G : Graph n} {s a b j x y t : Fin n}
  {W U S T : Finset (Fin n)} {k : Bool} {c d : VertexSet n}

def Ready (G : Graph n) (s : Fin n) (S : Finset (Fin n)) (c : VertexSet n) (u : Fin n) :=
  Two G S c u ∨ (G.adj s u = true ∧ ∃ v, Cross G S c u v)

theorem Ready.change (h : Ready G s S c j) (mem : j ∈ S) (sub : S ⊆ T)
    (same : ∀ i ∈ S, d i = c i) : Ready G s T d j := by
  rcases h with two|⟨mark,v,hit⟩
  · exact Or.inl (two.change mem sub same)
  exact Or.inr ⟨mark,v,hit.change mem sub same⟩

structure Sprout (G : Graph n) (s a b : Fin n) (k : Bool) where
  S : Finset (Fin n)
  c : VertexSet n
  root : a ∈ S
  color : c a = k
  first : ∃ j, Cross G S c a j ∧ j ≠ b
  ready : ∀ i ∈ S, i ≠ a → Ready G s S c i

theorem Sprout.all (A : Sprout G s a b k) (mark : G.adj s a = true) :
    ∀ i ∈ A.S, Ready G s A.S A.c i := by
  intro i hi
  by_cases ia : i = a
  · subst i
    obtain ⟨v,h,_⟩ := A.first
    exact Or.inr ⟨mark,v,h⟩
  exact A.ready i hi ia

/-- The region contains all accessible unmarked sites. A genuine
    nonroot can never be a port of either removed cubic, so its degree
    in W is at least four. -/
structure Zone (G : Graph n) (s : Fin n) (W U : Finset (Fin n)) (a b : Fin n) : Prop where
  sub : U ⊆ W
  root : a ∈ U
  avoid : b ∉ U
  first : 2 ≤ ((neigh G a W).erase b).card
  high : ∀ i ∈ U, i ≠ a → 4 ≤ degreeOn G W i
  closed : ∀ i ∈ U, ∀ j ∈ W, G.adj i j = true → G.adj s j = false → j ∈ U

def Options (G : Graph n) (s : Fin n) (W U : Finset (Fin n)) (a b : Fin n) (k : Bool) : Prop :=
  (∃ A : Sprout G s a b k, A.S ⊆ U) ∨
  ∃ X : Finset (Fin n), X ⊆ W \ U ∧ 2 ≤ X.card ∧ ∃ f : Bool, ∀ v ∈ X,
    ∃ A : Sprout G s a b k, A.S ⊆ insert v U ∧ A.c v = f

namespace Zone

theorem exitMark (Z : Zone G s W U a b) (it : t ∈ U) (jw : j ∈ W)
    (tj : G.adj t j = true) (out : j ∉ U) : G.adj s j = true := by
  cases h : G.adj s j with
  | true => rfl
  | false => exact False.elim (out (Z.closed t it j jw tj h))

theorem trivial (Z : Zone G s W U a b) (k : Bool)
    (off : ¬ ∃ y ∈ U, G.adj a y = true) : Options G s W U a b k := by
  let X := (neigh G a W).erase b
  have shape (i) (ix : i ∈ X) : i ≠ b ∧ i ∈ W ∧ G.adj a i = true ∧ i ∉ U := by
    obtain ⟨ib,h⟩ := Finset.mem_erase.mp ix
    obtain ⟨iw,ai⟩ := Finset.mem_filter.mp h
    exact ⟨ib,iw,ai,fun iu => off ⟨i,iu,ai⟩⟩
  right
  refine ⟨X,fun i h => Finset.mem_sdiff.mpr ⟨(shape i h).2.1,(shape i h).2.2.2⟩,
    Z.first,!k,?_⟩
  intro i ix
  obtain ⟨ib,iw,ai,out⟩ := shape i ix
  let d : VertexSet n := fun v => if v = a then k else !k
  have da : d a = k := by simp [d]
  have di : d i = !k := by simp [d,(distinct ai).symm]
  have ne : d a ≠ d i := by rw [da,di]; cases k <;> decide
  have root : a ∈ insert i U := Finset.mem_insert_of_mem Z.root
  have aa : a ∈ ({a,i} : Finset (Fin n)) := by simp
  have im : i ∈ ({a,i} : Finset (Fin n)) := by simp
  have done' (v) (hv : v ∈ ({a,i} : Finset (Fin n))) (va : v ≠ a) :
      Ready G s {a,i} d v := by
    have vi := Finset.mem_singleton.mp ((Finset.mem_insert.mp hv).resolve_left va)
    subst v
    exact Or.inr ⟨Z.exitMark Z.root iw ai out,a,aa,(G.symm _ _).trans ai,ne.symm⟩
  exact ⟨⟨{a,i},d,aa,da,⟨i,⟨im,ai,ne⟩,ib⟩,done'⟩,
    Finset.insert_subset root (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)),di⟩

theorem withExits (Z : Zone G s W U a b)
    (p : Walk G a c S t) (sub : S ⊆ U) (ca : c a = k) (ne : t ≠ a)
    (X : Finset (Fin n)) (exitSub : X ⊆ W \ U) (two : 2 ≤ X.card)
    (adj : ∀ v ∈ X, G.adj t v = true) : Options G s W U a b k := by
  right
  refine ⟨X,exitSub,two,!(c t),?_⟩
  intro v vx
  obtain ⟨vw,vu⟩ := Finset.mem_sdiff.mp (exitSub vx)
  have out : v ∉ S := fun h => vu (sub h)
  have mark := Z.exitMark (sub p.last) vw (adj v vx) vu
  obtain ⟨d,q,old,last⟩ := p.extend out (adj v vx)
  obtain ⟨i,ci⟩ := p.toFirst ne
  have first : Cross G (insert v S) d a i :=
    ci.change p.first (Finset.subset_insert _ _) old
  have ib : i ≠ b := fun e => Z.avoid (e ▸ sub ci.1)
  have va : v ≠ a := fun e => vu (e.symm ▸ Z.root)
  have live (j) (hj : j ∈ insert v S) (ja : j ≠ a) : Ready G s (insert v S) d j := by
    by_cases jv : j = v
    · subst j
      exact Or.inr ⟨mark,q.toLast va⟩
    exact Or.inl (q.interior hj ja jv)
  exact ⟨⟨insert v S,d,q.first,(old _ p.first).trans ca,⟨i,first,ib⟩,live⟩,
    Finset.insert_subset (Finset.mem_insert_self _ _) (sub.trans (Finset.subset_insert _ _)),last⟩

theorem long (Z : Zone G s W U a b)
    (p : Walk G a c S t) (sub : S ⊆ U) (ca : c a = k) (ne : t ≠ a)
    (full : ∀ j ∈ U, G.adj t j = true → j ∈ S) : Options G s W U a b k := by
  let N := neigh G t W
  let I := N.filter (fun v => v ∈ S)
  by_cases three : 2 < I.card
  · obtain ⟨i,j,l,hi,hj,hl,ij,il,jl⟩ := Finset.two_lt_card_iff.mp three
    have edge (v) (h : v ∈ I) : G.adj t v = true :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have mem (v) (h : v ∈ I) : v ∈ S := (Finset.mem_filter.mp h).2
    have good : Arm G U a (c a) := by
      have parity : c i = c j ∨ c i = c l ∨ c j = c l := by
        cases c i <;> cases c j <;> cases c l <;> decide
      rcases parity with h|h|h
      · exact EdgeSplit.armOfPair p sub ne (mem i hi) (mem j hj) ij (edge _ hi) (edge _ hj) h
      · exact EdgeSplit.armOfPair p sub ne (mem i hi) (mem l hl) il (edge _ hi) (edge _ hl) h
      exact EdgeSplit.armOfPair p sub ne (mem j hj) (mem l hl) jl (edge _ hj) (edge _ hl) h
    obtain ⟨T,d,tu,at',da,⟨i,ci⟩,done'⟩ := good
    exact Or.inl ⟨⟨T,d,at',da.trans ca,⟨i,ci,fun e => Z.avoid (e ▸ tu ci.1)⟩,
      fun j hj ja => Or.inl (done' j hj ja)⟩,tu⟩
  let X := N.filter (fun v => v ∉ S)
  have eq : I.card + X.card = N.card :=
    Finset.card_filter_add_card_filter_not (s := N) (fun v => v ∈ S)
  have high : 4 ≤ N.card := Z.high t (sub p.last) ne
  have outside : X ⊆ W \ U := by
    intro v vx
    obtain ⟨vn,vs⟩ := Finset.mem_filter.mp vx
    obtain ⟨vw,tv⟩ := Finset.mem_filter.mp vn
    exact Finset.mem_sdiff.mpr ⟨vw,fun vu => vs (full v vu tv)⟩
  exact Z.withExits p sub ca ne X outside (by omega)
    (fun _ vx => (Finset.mem_filter.mp (Finset.mem_filter.mp vx).1).2)

/-- Only two outcomes: an internal arm, or a freely selected exit
    among at least two marked sites, with the same demanded color. -/
theorem options (Z : Zone G s W U a b) (k : Bool) : Options G s W U a b k := by
  by_cases first : ∃ y ∈ U, G.adj a y = true
  · obtain ⟨y,yu,ay⟩ := first
    obtain ⟨S,c,t,sub,p,ca,ne,full⟩ := EdgeSplit.longest G U a y k Z.root yu ay
    exact Z.long p sub ca ne full
  exact Z.trivial k first

#print axioms Formal384b.HubFork.Zone.options
end Zone
end Formal384b.HubFork
