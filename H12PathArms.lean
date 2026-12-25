module

public import H12PathSeed

@[expose] public section

namespace Formal384b.EdgeSplit
variable {n : Nat} {G : Graph n} {c d : VertexSet n}
  {a b r t u v w x y : Fin n} {S T A B : Finset (Fin n)}

def Arm (G : Graph n) (A : Finset (Fin n)) (r : Fin n) (k : Bool) : Prop :=
  ∃ (S : Finset (Fin n)) (c : VertexSet n), S ⊆ A ∧ r ∈ S ∧ c r = k ∧ (∃ i, Cross G S c r i) ∧
    ∀ j ∈ S, j ≠ r → Two G S c j

def Seed (G : Graph n) (a b : Fin n) : Prop :=
  ∃ (S : Finset (Fin n)) (c : VertexSet n), a ∈ S ∧ b ∈ S ∧ c a = false ∧ c b = true ∧ ∀ j ∈ S, Two G S c j

theorem extra (old : ∃ i, Cross G S c u i) (off : v ∉ S) (hu : u ∈ S)
    (sub : S ⊆ T) (same : ∀ j ∈ S, d j = c j) (new : Cross G T d u v) : Two G T d u := by
  obtain ⟨i,h⟩ := old
  exact ⟨i,v,fun e => off (e ▸ h.1),h.change hu sub same,new⟩

theorem join (ab : G.adj a b = true) (apart : ∀ j ∈ A, j ∉ B)
    (left : Arm G A a false) (right : Arm G B b true) : Seed G a b := by
  obtain ⟨L,f,la,al,fa,oneL,hl⟩ := left
  obtain ⟨R,g,rb,br,gb,oneR,hr⟩ := right
  have ar : a ∉ R := fun h => apart a (la al) (rb h)
  have bl : b ∉ L := fun h => apart b (la h) (rb br)
  let d : VertexSet n := fun j => if j ∈ L then f j else g j
  have sl (j) (h : j ∈ L) : d j = f j := by simp [d,h]
  have sr (j) (h : j ∈ R) : d j = g j := by
    have no : j ∉ L := fun e => apart j (la e) (rb h)
    simp [d,no]
  have da := (sl a al).trans fa
  have db := (sr b br).trans gb
  have ll : L ⊆ L ∪ R := Finset.subset_union_left
  have rr : R ⊆ L ∪ R := Finset.subset_union_right
  refine ⟨L ∪ R,d,ll al,rr br,da,db,?_⟩
  intro j hj
  rcases Finset.mem_union.mp hj with jl|jr
  · by_cases e : j = a
    · subst j
      exact extra oneL bl al ll sl ⟨rr br,ab,by simp [da,db]⟩
    exact (hl j jl e).change jl ll sl
  · by_cases e : j = b
    · subst j
      exact extra oneR ar br rr sr ⟨ll al,(G.symm _ _).trans ab,by simp [da,db]⟩
    exact (hr j jr e).change jr rr sr

theorem cycleSeed (ab : G.adj a b = true) (p : Walk G b c S t)
    (off : a ∉ S) (ne : t ≠ b) (edge : G.adj a t = true)
    (cb : c b = true) (ct : c t = true) : Seed G a b := by
  let d : VertexSet n := fun j => if j = a then false else c j
  have da : d a = false := by simp [d]
  have same (j) (h : j ∈ S) : d j = c j := by
    have e : j ≠ a := fun eq => off (eq ▸ h)
    simp [d,e]
  have db := (same b p.first).trans cb
  have dt := (same t p.last).trans ct
  have sub : S ⊆ insert a S := Finset.subset_insert _ _
  have mem := Finset.mem_insert_self a S
  refine ⟨_,d,mem,sub p.first,da,db,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with e|h
  · subst j
    exact ⟨b,t,ne.symm,⟨sub p.first,ab,by simp [da,db]⟩,sub p.last,edge,by simp [da,dt]⟩
  by_cases jb : j = b
  · subst j
    exact extra (p.toFirst ne) off p.first sub same ⟨mem,(G.symm _ _).trans ab,by simp [db,da]⟩
  by_cases jt : j = t
  · subst j
    exact extra (p.toLast ne) off p.last sub same ⟨mem,(G.symm _ _).trans edge,by simp [dt,da]⟩
  exact (p.interior h jb jt).change h sub same

theorem armOfPair (p : Walk G r c S t) (sub : S ⊆ A) (ne : t ≠ r)
    (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
    (tx : G.adj t x = true) (ty : G.adj t y = true) (same : c x = c y) :
    Arm G A r (c r) := by
  obtain ⟨T,u,ts,q,out,prev⟩ := p.removeLast ne
  obtain ⟨U,z,ut,w,xu,yu,e⟩ :=
    q.pairPrefix (prev x hx (distinct tx).symm) (prev y hy (distinct ty).symm)
  have zt : G.adj z t = true := by
    rw [G.symm]
    rcases e with eq | eq
    · rw [eq]; exact tx
    · rw [eq]; exact ty
  have color : c z = c x := by
    rcases e with eq | eq
    · rw [eq]
    · rw [eq,same]
  have no : t ∉ U := fun h => out (ut h)
  obtain ⟨d,path,old,last⟩ := w.extend no zt
  have incl : insert t U ⊆ A := Finset.insert_subset (sub p.last)
    (fun _ h => sub (ts (ut h)))
  refine ⟨_,d,incl,path.first,old r w.first,path.toFirst ne,?_⟩
  intro j hj jr
  by_cases jt : j = t
  · subst j
    have diff : d t ≠ d x := by
      rw [last,old x xu,color]
      cases c x <;> decide
    have dy : d x = d y := by rw [old x xu,old y yu,same]
    exact ⟨x,y,xy,⟨Finset.mem_insert_of_mem xu,tx,diff⟩,
      Finset.mem_insert_of_mem yu,ty,by rw [←dy]; exact diff⟩
  exact path.interior hj jr jt

/-- A longest alternating simple path starting with any available edge.
    Colors are not fixed in advance, so the final vertex has no neighbor
    in A outside the support. -/
theorem longest (G : Graph n) (A : Finset (Fin n)) (r x : Fin n)
    (k : Bool) (hr : r ∈ A) (hx : x ∈ A) (rx : G.adj r x = true) :
    ∃ S c t, S ⊆ A ∧ Walk G r c S t ∧ c r = k ∧ t ≠ r ∧
      ∀ j ∈ A, G.adj t j = true → j ∈ S := by
  classical
  let P (T : Finset (Fin n)) := ∃ f i, Walk G r f T i ∧ f r = k ∧ i ≠ r
  let W := A.powerset.filter P
  have base : Walk G r (fun _ => k) {r} r := .start
  have xr := (distinct rx).symm
  obtain ⟨d,first,old,_⟩ := base.extend (by simpa using xr) rx
  have sub : insert x ({r} : Finset (Fin n)) ⊆ A :=
    Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hr)
  have nonempty : W.Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,d,x,first,old r base.first,xr⟩⟩
  obtain ⟨S,sw,mx⟩ := Finset.exists_max_image W Finset.card nonempty
  obtain ⟨pow,c,t,p,col,ne⟩ := Finset.mem_filter.mp sw
  have sa := Finset.mem_powerset.mp pow
  refine ⟨S,c,t,sa,p,col,ne,?_⟩
  intro j ja edge
  by_contra no
  obtain ⟨f,q,earlier,_⟩ := p.extend no edge
  have nr : j ≠ r := fun h => no (h.symm ▸ p.first)
  have better : insert j S ∈ W := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset ja sa),f,j,q,(earlier _ p.first).trans col,nr⟩
  have bad := mx _ better
  rw [Finset.card_insert_of_notMem no] at bad
  omega

#print axioms longest
#print axioms armOfPair
end Formal384b.EdgeSplit