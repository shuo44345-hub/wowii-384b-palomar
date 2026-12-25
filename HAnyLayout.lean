module

public import HAnyZone

@[expose] public section

namespace Formal384b.HubFork
open EdgeSplit (Cross Two distinct)
open H11Rank (degreeOn)
open H12Two (neigh)
variable {n : Nat} {G : Graph n} {W U B : Finset (Fin n)} {s a b r t v : Fin n} {k : Bool}

/-- Port geometry. p,q are the ports of the rank-two cubic, r,t those
    of the rank-three cubic. The only allowed overlap is p=r. -/
structure Layout (G : Graph n) where
  W : Finset (Fin n)
  s : Fin n
  p : Fin n
  q : Fin n
  r : Fin n
  t : Fin n
  pw : p ∈ W
  qw : q ∈ W
  rw : r ∈ W
  tw : t ∈ W
  pq : p ≠ q
  pt : p ≠ t
  qr : q ≠ r
  qt : q ≠ t
  rt : r ≠ t
  mp : G.adj s p = true
  mr : G.adj s r = true
  mt : G.adj s t = true
  edge : G.adj r t = true
  split : (G.adj s q = true ∧ G.adj p q = false) ∨
    (G.adj s q = false ∧ G.adj p q = true)
  firstQ : 2 ≤ ((neigh G q W).erase p).card
  firstP : p ≠ r → G.adj s q = true → 2 ≤ ((neigh G p W).erase q).card
  high : ∀ v ∈ W, v ≠ q → G.adj s v = false → 4 ≤ degreeOn G W v
  support : ∀ v ∈ W, v ≠ q → G.adj s v = false → ∀ u ∈ W, G.adj v u = true →
    ∃ w ∈ W, G.adj v w = true ∧ G.adj u w = true

def Offers (G : Graph n) (s : Fin n) (B U : Finset (Fin n)) (a b : Fin n) (k : Bool) : Prop :=
  ∃ X : Finset (Fin n), X ⊆ B ∧ 2 ≤ X.card ∧ ∃ f : Bool, ∀ v ∈ X,
    ∃ A : Sprout G s a b k, A.S ⊆ insert v U ∧ (v ∈ A.S → A.c v = f)

theorem Options.offers (O : Options G s W U a b k) (out : W \ U ⊆ B)
    (apart : ∀ i ∈ B, i ∉ U) (br : r ∈ B) (bt : t ∈ B) (rt : r ≠ t) :
    Offers G s B U a b k := by
  rcases O with ⟨A,sub⟩|⟨X,xb,two,f,good⟩
  · refine ⟨{r,t},Finset.insert_subset br (Finset.singleton_subset_iff.mpr bt),
      by simp [rt],false,?_⟩
    intro v hv
    have vb : v ∈ B := (Finset.insert_subset br (Finset.singleton_subset_iff.mpr bt)) hv
    exact ⟨A,sub.trans (Finset.subset_insert _ _),fun h => False.elim (apart v vb (sub h))⟩
  refine ⟨X,xb.trans out,two,f,?_⟩
  intro v vx
  obtain ⟨A,sub,col⟩ := good v vx
  exact ⟨A,sub,fun _ => col⟩

theorem another (X : Finset (Fin n)) (two : 2 ≤ X.card) (i : Fin n) : ∃ j ∈ X, j ≠ i := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp two
  by_cases xi : x = i
  · subst x; exact ⟨y,hy,ne.symm⟩
  exact ⟨x,hx,xi⟩

namespace Layout
variable (L : Layout G)

def Partial : Prop :=
  ∃ S ⊆ L.W, ∃ c : VertexSet n, L.p ∈ S ∧ L.q ∈ S ∧ c L.p = true ∧ c L.q = false ∧
    (L.r ∈ S → L.t ∈ S → c L.r ≠ c L.t) ∧
    ∀ i ∈ S, i ≠ L.r → i ≠ L.t → Ready G L.s S c i

def Pinned : Prop :=
  ∃ S ⊆ L.W, ∃ c : VertexSet n, L.p ∈ S ∧ L.q ∈ S ∧ L.r ∈ S ∧ L.t ∈ S ∧
    c L.p ≠ c L.q ∧ c L.r ≠ c L.t ∧ ∀ i ∈ S, Ready G L.s S c i

/-- Orient r,t after constructing the remaining pins. Their real
    mutual edge pays the missing crossings for both. -/
theorem orient (P : L.Partial) : L.Pinned := by
  obtain ⟨S,sw,c,ps,qs,cp,cq,both,good⟩ := P
  let k := if L.r ∈ S then c L.r else !(c L.t)
  let T := insert L.r (insert L.t S)
  let d : VertexSet n := fun i => if i = L.r then k else if i = L.t then !k else c i
  have dr : d L.r = k := by simp [d]
  have dt : d L.t = !k := by simp [d,L.rt.symm]
  have diff : d L.r ≠ d L.t := by rw [dr,dt]; cases k <;> decide
  have same (i) (hi : i ∈ S) : d i = c i := by
    by_cases ir : i = L.r
    · subst i; simp [dr,k,hi]
    by_cases it : i = L.t
    · subst i
      rw [dt]
      by_cases rs : L.r ∈ S
      · have h := both rs hi
        simp only [k,if_pos rs]
        cases xr : c L.r <;> cases xt : c L.t <;> simp_all
      simp [k,rs]
    simp [d,ir,it]
  have st : S ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have rm : L.r ∈ T := Finset.mem_insert_self _ _
  have tm : L.t ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨T,Finset.insert_subset L.rw (Finset.insert_subset L.tw sw),d,
    st ps,st qs,rm,tm,by rw [same _ ps,same _ qs,cp,cq]; decide,diff,?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with e|h
  · subst i; exact Or.inr ⟨L.mr,L.t,tm,L.edge,diff⟩
  rcases Finset.mem_insert.mp h with e|is'
  · subst i; exact Or.inr ⟨L.mt,L.r,rm,(G.symm _ _).trans L.edge,diff.symm⟩
  by_cases ir : i = L.r
  · subst i; exact Or.inr ⟨L.mr,L.t,tm,L.edge,diff⟩
  by_cases it : i = L.t
  · subst i; exact Or.inr ⟨L.mt,L.r,rm,(G.symm _ _).trans L.edge,diff.symm⟩
  exact (good i is' ir it).change is' st same

def dark : Finset (Fin n) := L.W.filter (fun i => G.adj L.s i = false)

theorem darkOff (mark : G.adj L.s v = true) : v ∉ L.dark := by
  intro h
  have no := (Finset.mem_filter.mp h).2
  rw [mark] at no
  contradiction

theorem singleZone : Zone G L.s L.W (insert L.q L.dark) L.q L.p where
  sub := Finset.insert_subset L.qw (Finset.filter_subset _ _)
  root := Finset.mem_insert_self _ _
  avoid := by simp [L.pq,L.darkOff L.mp]
  first := L.firstQ
  high := by
    intro i hi iq
    obtain ⟨iw,off⟩ := Finset.mem_filter.mp ((Finset.mem_insert.mp hi).resolve_left iq)
    exact L.high _ iw iq off
  closed := fun _ _ _ jw _ m => Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨jw,m⟩)

#print axioms Formal384b.HubFork.Layout.orient
#print axioms Formal384b.HubFork.Layout.singleZone
end Layout
end Formal384b.HubFork
