module

public import H12OneCorridor
public import H12OneOdd

@[expose] public section

/- Arbitrary-order path-cut theorem. The smaller part of a two-sided
   guarded cut always has at most half the vertices. Neither its order
   nor its parity is specified in this theorem. -/

namespace Formal384b.H12One
open H11Rank (degreeOn)
variable {n : Nat} {G : Graph n}

/-- This form needs only local information at vertices
    with independent neighborhoods in the doubly deleted graph. -/
structure AnyFrame (G : Graph n) where
  K : Finset (Fin n)
  e : Fin n
  a : Fin n
  b : Fin n
  mem : e ∈ K
  left : a ∈ K.erase e
  right : b ∈ K.erase e
  ne : a ≠ b
  ea : G.adj e a = true
  eb : G.adj e b = true
  floor : ∀ x ∈ K.erase e, 3 ≤ degreeOn G K x
  off : ∀ x ∈ K.erase e, x ≠ a → x ≠ b → 3 ≤ degreeOn G (K.erase e) x
  inj : Set.InjOn G.trianglesAt (↑(K.erase e) : Set (Fin n))
  count : ∀ x ∈ K.erase e, x ≠ a → x ≠ b →
    (∀ y ∈ K.erase e, G.adj x y = true →
      ∀ z ∈ K.erase e, G.adj x z = true → G.adj y z ≠ true) →
    G.trianglesAt x ≤ degreeOn G (K.erase e) x ∧ 3 ≤ G.trianglesAt x

abbrev AnyFrame.J (F : AnyFrame G) := F.K.erase F.e

def AnyFrame.Target (F : AnyFrame G) : Prop :=
  ∃ D : Finset (Fin n), D ⊆ F.K ∧ 2 * D.card ≤ F.K.card ∧ (F.a ∈ D ∨ F.e ∈ D) ∧
    ∀ u ∈ F.K, u ∉ D → 2 ≤ degreeOn G D u

end Formal384b.H12One

namespace Formal384b.H12One
open EdgeSplit
variable {n : Nat} {G : Graph n} {a b x y z u v : Fin n}
  {S T W P Q J : Finset (Fin n)}

namespace AnyFrame
variable (F : AnyFrame G)

noncomputable def R : Finset (Fin n) := by
  classical
  exact F.J.filter (fun t => t = F.a ∨ t = F.b ∨
    ∃ S, S ⊆ F.J ∧ Trail G F.a S F.b ∧ t ∈ S)

theorem core (i : Fin n) :
    i ∈ F.R ↔ i ∈ F.J ∧ (i = F.a ∨ i = F.b ∨
      ∃ S, S ⊆ F.J ∧ Trail G F.a S F.b ∧ i ∈ S) := by
  classical
  exact Finset.mem_filter

theorem rj : F.R ⊆ F.J := fun i h => ((F.core i).mp h).1
theorem inA : F.a ∈ F.R := (F.core _).mpr ⟨F.left,Or.inl rfl⟩
theorem inB : F.b ∈ F.R := (F.core _).mpr ⟨F.right,Or.inr (Or.inl rfl)⟩

theorem within (s : S ⊆ F.J) (p : Trail G F.a S F.b) : S ⊆ F.R :=
  fun i hi => (F.core i).mpr ⟨s hi,Or.inr (Or.inr ⟨S,s,p,hi⟩)⟩

theorem linkAlong (s : S ⊆ F.J) (p : Trail G F.a S F.b) (hx : x ∈ S)
    (hy : y ∈ F.R) (ne : x ≠ y) : Pair G F.R F.a F.b x y := by
  have sr := F.within s p
  by_cases ys : y ∈ S
  · exact (trailPair p hx ys ne).lift sr
  rcases ((F.core y).mp hy).2 with e|e|⟨Q,qj,q,yq⟩
  · exact False.elim (ys (e.symm ▸ p.first))
  · exact False.elim (ys (e.symm ▸ p.last))
  by_cases xq : x ∈ Q
  · exact (trailPair q xq yq ne).lift (F.within qj q)
  obtain ⟨U,uq,pre⟩ := q.choose_spec.toVertex yq
  have pref : Trail G F.a U y := ⟨_,pre⟩
  obtain ⟨T,z,tu,zs,leg,meet⟩ := pref.touch p.first
  have nz : x ≠ z := fun h => xq (h.symm ▸ uq (tu leg.first))
  exact (trailPair p hx zs nz).slide leg meet sr
    (fun _ it => F.within qj q (uq (tu it)))

theorem link (hx : x ∈ F.R) (hy : y ∈ F.R) (ne : x ≠ y) : Pair G F.R F.a F.b x y := by
  have ab : Link G F.R F.a F.b F.a F.b :=
    ⟨{F.a},{F.b},Finset.singleton_subset_iff.mpr F.inA,
      Finset.singleton_subset_iff.mpr F.inB,Trail.root _ _,Trail.root _ _,
      fun _ ia ib => F.ne ((Finset.mem_singleton.mp ia).symm.trans (Finset.mem_singleton.mp ib))⟩
  rcases ((F.core x).mp hx).2 with e|e|⟨S,s,p,m⟩
  · subst x
    rcases ((F.core y).mp hy).2 with eq|eq|⟨S,s,p,m⟩
    · exact False.elim (ne eq.symm)
    · subst y; exact Or.inl ab
    exact F.linkAlong s p p.first hy ne
  · subst x
    rcases ((F.core y).mp hy).2 with eq|eq|⟨S,s,p,m⟩
    · subst y; exact Or.inr ab.back
    · exact False.elim (ne eq.symm)
    exact F.linkAlong s p p.last hy ne
  exact F.linkAlong s p m hy ne

/-- The exterior reachable from x with no further core contact. -/
noncomputable def limb (x : Fin n) : Finset (Fin n) := by
  classical
  exact (F.J \ F.R).filter (fun t => ∃ S, S ⊆ F.J ∧ Trail G x S t ∧
    ∀ i ∈ S, i ∈ F.R → i = x)

theorem limbIff (x t : Fin n) : t ∈ F.limb x ↔
    t ∈ F.J \ F.R ∧ ∃ S, S ⊆ F.J ∧ Trail G x S t ∧
    ∀ i ∈ S, i ∈ F.R → i = x := by
  classical
  exact Finset.mem_filter

theorem limbOff (h : y ∈ F.limb x) : y ∈ F.J ∧ y ∉ F.R :=
  Finset.mem_sdiff.mp ((F.limbIff _ _).mp h).1

theorem immediate (hx : x ∈ F.R) (hy : y ∈ F.J) (out : y ∉ F.R)
    (xy : G.adj x y = true) : y ∈ F.limb x := by
  have ne := (distinct xy).symm
  refine (F.limbIff _ _).mpr ⟨Finset.mem_sdiff.mpr ⟨hy,out⟩,{y,x},
    Finset.insert_subset hy (Finset.singleton_subset_iff.mpr (F.rj hx)),
    (Trail.root G x).step (by simpa using ne) xy,?_⟩
  intro i hi ir
  exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hi).resolve_left (fun e => out (e ▸ ir)))

theorem close (hx : x ∈ F.R) (h : v ∈ F.limb x) (wj : u ∈ F.J)
    (vw : G.adj v u = true) : u = x ∨ u ∈ F.limb x := by
  obtain ⟨vo,S,sj,p,meet⟩ := (F.limbIff _ _).mp h
  by_cases ur : u ∈ F.R
  · left
    by_contra ne
    have us : u ∉ S := fun m => ne (meet u m ur)
    have sep : ∀ i ∈ insert u S, i ∈ F.R → i = x ∨ i = u := by
      intro i hi ir
      rcases Finset.mem_insert.mp hi with e|m
      · exact Or.inr e
      exact Or.inl (meet i m ir)
    obtain ⟨T,tj,q,sub⟩ := (F.link hx ur (Ne.symm ne)).thread (p.step us vw) sep F.rj
      (Finset.insert_subset wj sj)
    exact (Finset.mem_sdiff.mp vo).2 (F.within tj q (sub (Finset.mem_insert_of_mem p.last)))
  right
  obtain ⟨T,sub,q⟩ := p.more vw
  refine (F.limbIff _ _).mpr ⟨Finset.mem_sdiff.mpr ⟨wj,ur⟩,T,
    Finset.Subset.trans sub (Finset.insert_subset wj sj),q,?_⟩
  intro i hi ir
  exact meet i ((Finset.mem_insert.mp (sub hi)).resolve_left (fun e => ur (e ▸ ir))) ir

theorem separate (hx : x ∈ F.R) (hy : y ∈ F.R) (ne : x ≠ y) :
    ∀ i ∈ F.limb x, i ∉ F.limb y := by
  intro i ix iy
  obtain ⟨_,S,sj,ps,m⟩ := (F.limbIff _ _).mp iy
  have prop : ∀ T t c, Walk G i c T t → T ⊆ S → t ∈ F.limb x := by
    intro T t c p
    induction p with
    | start => exact fun _ => ix
    | @step T r w prev fresh edge d ih =>
      intro sub
      have old := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)
      have ws := sub (Finset.mem_insert_self _ _)
      rcases F.close hx old (sj ws) edge with e|h
      · subst w; exact False.elim (ne (m x ws hx))
      exact h
  exact (F.limbOff (prop _ _ _ (reverseWalk ps.choose_spec) (Finset.Subset.refl _))).2 hy

end AnyFrame
end Formal384b.H12One

namespace Formal384b.H12One.AnyFrame
open EdgeSplit H12Two H11Rank
variable {n : Nat} {G : Graph n} {x y z : Fin n} (F : AnyFrame G)

def Branch (x : Fin n) : Prop :=
  ∃ y ∈ F.J, y ∉ F.R ∧ G.adj x y = true

def Only : Prop :=
  ∀ x ∈ F.R, F.Branch x → ∀ y ∈ F.R, F.Branch y → x = y

def Free (x : Fin n) : Prop :=
  x ∈ F.R ∧ x ≠ F.a ∧ x ≠ F.b ∧ ¬ F.Branch x

theorem twoJ (hx : x ∈ F.J) : 2 ≤ degreeOn G F.J x := by
  have hi := F.floor x hx
  have eq := degInsert G x F.e F.J (Finset.notMem_erase _ _)
  have back : insert F.e F.J = F.K := Finset.insert_erase F.mem
  rw [back] at eq
  cases e : G.adj x F.e <;> rw [e] at eq <;> simp only [Bool.toNat_false,Bool.toNat_true] at eq <;> omega

theorem rightOff (hx : x ∈ F.J) (y : Fin n) :
    ∃ z ∈ F.J, z ≠ y ∧ G.adj x z = true := by
  have size : 1 < (neigh G x F.J).card := F.twoJ hx
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp size
  obtain ⟨uj,xu⟩ := Finset.mem_filter.mp hu
  obtain ⟨vj,xv⟩ := Finset.mem_filter.mp hv
  by_cases uy : u = y
  · subst u; exact ⟨v,vj,ne.symm,xv⟩
  exact ⟨u,uj,uy,xu⟩

theorem stay (nb : ¬ F.Branch x) (yj : y ∈ F.J) (xy : G.adj x y = true) : y ∈ F.R := by
  by_contra off
  exact nb ⟨y,yj,off,xy⟩

theorem someFree (no : ¬ Even G F.J F.a F.b) (one : F.Only) : ∃ x, F.Free x := by
  by_contra none
  have must (i : Fin n) (ir : i ∈ F.R) (ia : i ≠ F.a) (ib : i ≠ F.b) : F.Branch i := by
    by_contra nb
    exact none ⟨i,ir,ia,ib,nb⟩
  have offA : ¬ F.Branch F.a := by
    intro ba
    have nb : ¬ F.Branch F.b := fun bb => F.ne (one _ F.inA ba _ F.inB bb)
    obtain ⟨v,vj,va,bv⟩ := F.rightOff F.right F.a
    have vr := F.stay nb vj bv
    exact va (one _ vr (must _ vr va (distinct bv).symm) _ F.inA ba)
  obtain ⟨u,uj,ub,au⟩ := F.rightOff F.left F.b
  have ur := F.stay offA uj au
  have bu := must _ ur (distinct au).symm ub
  have offB : ¬ F.Branch F.b := fun bb => ub (one _ ur bu _ F.inB bb)
  obtain ⟨v,vj,va,bv⟩ := F.rightOff F.right F.a
  have vr := F.stay offB vj bv
  have eq := one _ vr (must _ vr va (distinct bv).symm) _ ur bu
  exact noCommon no F.left F.right F.ne uj au (eq ▸ bv)

theorem freeRank (no : ¬ Even G F.J F.a F.b) (hx : F.Free x) :
    G.trianglesAt x ≤ degreeOn G F.J x ∧ 3 ≤ G.trianglesAt x := by
  obtain ⟨xr,xa,xb,nb⟩ := hx
  have rank := F.count x (F.rj xr) xa xb (by
    intro y yj xy z zj xz yz
    have yr := F.stay nb yj xy
    exact (F.link xr yr (distinct xy)).noTriangle F.rj no xy zj xz yz)
  exact rank

/-- A highest-rank unbranched interior vertex of rank d has at least d
    neighbors. At most one is a terminal and at most one branches.
    The remaining d-2 would need distinct ranks in [3,d), impossible. -/
theorem many (no : ¬ Even G F.J F.a F.b) :
    ∃ x ∈ F.R, F.Branch x ∧ ∃ y ∈ F.R, F.Branch y ∧ x ≠ y := by
  classical
  by_contra bad
  have one : F.Only := by
    intro x xr bx y yr by'
    by_contra ne
    exact bad ⟨x,xr,bx,y,yr,by',ne⟩
  obtain ⟨w,fw⟩ := F.someFree no one
  let U := F.J.filter F.Free
  have uw : w ∈ U := Finset.mem_filter.mpr ⟨F.rj fw.1,fw⟩
  obtain ⟨x,xu,best⟩ := Finset.exists_max_image U G.trianglesAt ⟨w,uw⟩
  obtain ⟨xj,fx⟩ := Finset.mem_filter.mp xu
  obtain ⟨count,lo⟩ := F.freeRank no fx
  let N := neigh G x F.J
  let port := fun i => i = F.a ∨ i = F.b
  let M := N.filter (fun i => ¬ port i)
  let B := M.filter (fun i => ¬ F.Branch i)
  have nsize : G.trianglesAt x ≤ N.card := count
  have allR (i) (iN : i ∈ N) : i ∈ F.R := by
    obtain ⟨h,e⟩ := Finset.mem_filter.mp iN
    exact F.stay fx.2.2.2 h e
  have aOnly : (N.filter port).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨un,up⟩ := Finset.mem_filter.mp hu
    obtain ⟨vn,vp⟩ := Finset.mem_filter.mp hv
    have ux := (G.symm u x).trans (Finset.mem_filter.mp un).2
    have vx := (G.symm v x).trans (Finset.mem_filter.mp vn).2
    rcases up with rfl|rfl <;> rcases vp with rfl|rfl
    · rfl
    · exact False.elim (noCommon no F.left F.right F.ne xj ux vx)
    · exact False.elim (noCommon no F.left F.right F.ne xj vx ux)
    · rfl
  have bOnly : (M.filter F.Branch).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨um,bu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vm,bv⟩ := Finset.mem_filter.mp hv
    exact one _ (allR _ (Finset.mem_filter.mp um).1) bu _
      (allR _ (Finset.mem_filter.mp vm).1) bv
  have small (i) (hi : i ∈ B) :
      i ∈ F.J ∧ 3 ≤ G.trianglesAt i ∧ G.trianglesAt i < G.trianglesAt x := by
    obtain ⟨im,nb⟩ := Finset.mem_filter.mp hi
    obtain ⟨in',np⟩ := Finset.mem_filter.mp im
    obtain ⟨ij,xi⟩ := Finset.mem_filter.mp in'
    have fi : F.Free i := ⟨allR _ in',fun e => np (Or.inl e),fun e => np (Or.inr e),nb⟩
    have top := best i (Finset.mem_filter.mpr ⟨ij,fi⟩)
    have ne : G.trianglesAt i ≠ G.trianglesAt x :=
      fun eq => distinct xi (F.inj xj ij eq.symm)
    exact ⟨ij,(F.freeRank no fi).2,lt_of_le_of_ne top ne⟩
  let code := fun i => G.trianglesAt i - 3
  have mono : Set.InjOn code (↑B : Set (Fin n)) := by
    intro i hi j hj eq
    obtain ⟨ij,fi,_⟩ := small i hi
    obtain ⟨jj,fj,_⟩ := small j hj
    unfold code at eq
    exact F.inj ij jj (by omega)
  have range : B.image code ⊆ Finset.range (G.trianglesAt x - 3) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨_,low,high⟩ := small i hi
    exact Finset.mem_range.mpr (by unfold code; omega)
  have cap := Finset.card_le_card range
  rw [Finset.card_image_of_injOn mono,Finset.card_range] at cap
  have c1 : (N.filter port).card + M.card = N.card :=
    Finset.card_filter_add_card_filter_not (s := N) port
  have c2 : (M.filter F.Branch).card + B.card = M.card :=
    Finset.card_filter_add_card_filter_not (s := M) F.Branch
  omega

end Formal384b.H12One.AnyFrame

namespace Formal384b.H12One.AnyFrame
open EdgeSplit H12Two H11Rank
variable {n : Nat} {G : Graph n} {x y r t : Fin n} {S T : Finset (Fin n)}
  {c : VertexSet n} (F : AnyFrame G)

theorem tailArm (sr : S ⊆ F.R) (p : Trail G r S x)
    (br : F.Branch x) : Arm G (S ∪ F.limb x) r true := by
  classical
  let A := S ∪ F.limb x
  have xr := sr p.last
  obtain ⟨v,vj,vo,xv⟩ := br
  have vl := F.immediate xr vj vo xv
  have out : v ∉ S := fun h => vo (sr h)
  obtain ⟨f,q,fr⟩ := (p.step out xv).bright
  let P := fun U => x ∈ U ∧ ∃ d t, Walk G r d U t ∧ d r = true ∧ t ∈ F.limb x
  let W := A.powerset.filter P
  have sub : insert v S ⊆ A := Finset.insert_subset (Finset.mem_union_right _ vl)
    Finset.subset_union_left
  have nonempty : W.Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,
      Finset.mem_insert_of_mem p.last,f,v,q,fr,vl⟩⟩
  obtain ⟨U,uw,mx⟩ := Finset.exists_max_image W Finset.card nonempty
  obtain ⟨pow,xu,g,t,path,gr,tl⟩ := Finset.mem_filter.mp uw
  have ua := Finset.mem_powerset.mp pow
  have tj := F.limbOff tl
  have tr : t ≠ r := fun e => tj.2 (e.symm ▸ sr p.first)
  have ta : t ≠ F.a := fun e => tj.2 (e.symm ▸ F.inA)
  have tb : t ≠ F.b := fun e => tj.2 (e.symm ▸ F.inB)
  have all (i : Fin n) (ij : i ∈ F.J) (ti : G.adj t i = true) : i ∈ U := by
    rcases F.close xr tl ij ti with e|il
    · exact e.symm ▸ xu
    by_contra fresh
    obtain ⟨k,longer,old,_⟩ := path.extend fresh ti
    have ia : i ∈ A := Finset.mem_union_right _ il
    have inW : insert i U ∈ W := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset ia ua),
        Finset.mem_insert_of_mem xu,k,i,longer,(old _ path.first).trans gr,il⟩
    have wrong := mx _ inW
    rw [Finset.card_insert_of_notMem fresh] at wrong
    omega
  have full : 2 < (neigh G t F.J).card := F.off t tj.1 ta tb
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp full
  obtain ⟨im,ti⟩ := Finset.mem_filter.mp hi
  obtain ⟨jm,ttj⟩ := Finset.mem_filter.mp hj
  obtain ⟨km,tk⟩ := Finset.mem_filter.mp hk
  have eq : g i = g j ∨ g i = g k ∨ g j = g k := by
    cases g i <;> cases g j <;> cases g k <;> decide
  change Arm G A r true
  rw [← gr]
  rcases eq with e|e|e
  · exact armOfPair path ua tr (all _ im ti) (all _ jm ttj) ij ti ttj e
  · exact armOfPair path ua tr (all _ im ti) (all _ km tk) ik ti tk e
  exact armOfPair path ua tr (all _ jm ttj) (all _ km tk) jk ttj tk e

def Arms : Prop := ∃ A B : Finset (Fin n), A ⊆ F.J ∧ B ⊆ F.J ∧
  (∀ i ∈ A, i ∉ B) ∧ Arm G A F.a true ∧ Arm G B F.b true

theorem pairArms (hx : x ∈ F.R) (hy : y ∈ F.R)
    (bx : F.Branch x) (by' : F.Branch y) (ne : x ≠ y)
    (p : Link G F.R F.a F.b x y) : F.Arms := by
  obtain ⟨A,B,ar,br,pa,pb,apart⟩ := p
  have lj (w : Fin n) : F.limb w ⊆ F.J := fun i h => (F.limbOff h).1
  refine ⟨A ∪ F.limb x,B ∪ F.limb y,
    Finset.union_subset (Finset.Subset.trans ar F.rj) (lj x),
    Finset.union_subset (Finset.Subset.trans br F.rj) (lj y),?_,
    F.tailArm ar pa bx,F.tailArm br pb by'⟩
  intro i ia ib
  rcases Finset.mem_union.mp ia with ai|xi <;> rcases Finset.mem_union.mp ib with bi|yi
  · exact apart i ai bi
  · exact (F.limbOff yi).2 (ar ai)
  · exact (F.limbOff xi).2 (br bi)
  exact F.separate hx hy ne i xi yi

theorem twoArms (no : ¬ Even G F.J F.a F.b) : F.Arms := by
  obtain ⟨x,hx,bx,y,hy,by',ne⟩ := F.many no
  rcases F.link hx hy ne with p|p
  · exact F.pairArms hx hy bx by' ne p
  exact F.pairArms hy hx by' bx ne.symm p.back

end Formal384b.H12One.AnyFrame

namespace Formal384b.H12One.AnyFrame
open EdgeSplit (Cross Two)
open H11Rank (induced induced_degree degreeOn)
variable {n : Nat} {G : Graph n}

private theorem otherColor {i j : Bool} (ne : i ≠ j) : j = !i := by
  cases i <;> cases j <;> first | rfl | exact False.elim (ne rfl)

/-- Only the active vertices participate. Deleting all other
    edges before cut completion prevents the algorithm from counting a
    guard that is about to be omitted along with the original hub. -/
theorem completeOnK (F : AnyFrame G)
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

theorem ofSeed (F : AnyFrame G)
    (seed : ∃ S : Finset (Fin n), S ⊆ F.K ∧ ∃ c : VertexSet n,
      F.e ∈ S ∧ F.a ∈ S ∧ c F.e = false ∧ c F.a = true ∧ ∀ j ∈ S, EdgeSplit.Two G S c j) :
    F.Target := by
  obtain ⟨c,ce,ca,cut⟩ := F.completeOnK seed
  have small : ∃ k, 2 * (F.K.filter (fun i => c i = k)).card ≤ F.K.card := by
    have eq := Finset.card_filter_add_card_filter_not (s := F.K) (fun i => c i = true)
    have flip : (F.K.filter (fun i => ¬ c i = true)) =
        (F.K.filter (fun i => c i = false)) := by
      ext i
      cases h : c i <;> simp [h]
    rw [flip] at eq
    by_cases t : 2 * (F.K.filter (fun i => c i = true)).card ≤ F.K.card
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

end Formal384b.H12One.AnyFrame

namespace Formal384b.H12One.AnyFrame
open EdgeSplit
variable {n : Nat} {G : Graph n} (F : AnyFrame G)

/-- Both terminals have one opposite neighbor in J. All other pins
    already have two. The vertex e supplies the missing second guard. -/
def Ready : Prop :=
  ∃ S : Finset (Fin n), S ⊆ F.J ∧ ∃ c : VertexSet n,
    F.a ∈ S ∧ F.b ∈ S ∧ c F.a = true ∧ c F.b = true ∧
    (∃ i, Cross G S c F.a i) ∧ (∃ i, Cross G S c F.b i) ∧
    ∀ j ∈ S, j ≠ F.a → j ≠ F.b → Two G S c j

theorem evenReady (h : Even G F.J F.a F.b) : F.Ready := by
  obtain ⟨S,sj,c,p,ca,cb⟩ := h
  exact ⟨S,sj,c,p.first,p.last,ca,cb,p.toFirst F.ne.symm,p.toLast F.ne.symm,
    fun _ hj ja jb => p.interior hj ja jb⟩

theorem armsReady (h : F.Arms) : F.Ready := by
  obtain ⟨A,B,aj,bj,apart,left,right⟩ := h
  obtain ⟨L,f,la,al,fa,oneL,hl⟩ := left
  obtain ⟨R,g,rb,br,gb,oneR,hr⟩ := right
  let d : VertexSet n := fun i => if i ∈ L then f i else g i
  have sl (i) (h : i ∈ L) : d i = f i := by simp [d,h]
  have sr (i) (h : i ∈ R) : d i = g i := by
    have no : i ∉ L := fun l => apart i (la l) (rb h)
    simp [d,no]
  have ll : L ⊆ L ∪ R := Finset.subset_union_left
  have rr : R ⊆ L ∪ R := Finset.subset_union_right
  obtain ⟨u,hu⟩ := oneL
  obtain ⟨v,hv⟩ := oneR
  refine ⟨L ∪ R,Finset.union_subset (Finset.Subset.trans la aj) (Finset.Subset.trans rb bj),
    d,ll al,rr br,(sl _ al).trans fa,(sr _ br).trans gb,
    ⟨u,hu.change al ll sl⟩,⟨v,hv.change br rr sr⟩,?_⟩
  intro j hj ja jb
  rcases Finset.mem_union.mp hj with jl|jr
  · exact (hl j jl ja).change jl ll sl
  exact (hr j jr jb).change jr rr sr

theorem finish (h : F.Ready) : F.Target := by
  obtain ⟨S,sj,c,as',bs,ca,cb,left,right,mid⟩ := h
  have off : F.e ∉ S := fun e => (Finset.mem_erase.mp (sj e)).1 rfl
  let d : VertexSet n := fun i => if i = F.e then false else c i
  have de : d F.e = false := by simp [d]
  have same (j) (hj : j ∈ S) : d j = c j := by
    have ne : j ≠ F.e := fun eq => off (eq ▸ hj)
    simp [d,ne]
  have da := (same _ as').trans ca
  have db := (same _ bs).trans cb
  have sub : S ⊆ insert F.e S := Finset.subset_insert _ _
  have ee : F.e ∈ insert F.e S := Finset.mem_insert_self _ _
  have sk : S ⊆ F.K := fun _ i => (Finset.mem_erase.mp (sj i)).2
  apply F.ofSeed
  refine ⟨insert F.e S,Finset.insert_subset F.mem sk,d,ee,sub as',de,da,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with h|js
  · subst j
    exact ⟨F.a,F.b,F.ne,⟨sub as',F.ea,by simp [de,da]⟩,sub bs,F.eb,by simp [de,db]⟩
  by_cases ja : j = F.a
  · subst j
    exact extra left off as' sub same ⟨ee,(G.symm _ _).trans F.ea,by simp [da,de]⟩
  by_cases jb : j = F.b
  · subst j
    exact extra right off bs sub same ⟨ee,(G.symm _ _).trans F.eb,by simp [db,de]⟩
  exact (mid _ js ja jb).change js sub same

/-- No catalogue, solver, or externally supplied branch implementation. -/
theorem solve : F.Target := by
  by_cases even : Even G F.J F.a F.b
  · exact F.finish (F.evenReady even)
  exact F.finish (F.armsReady (F.twoArms even))

end Formal384b.H12One.AnyFrame

#print axioms Formal384b.H12One.AnyFrame.many
#print axioms Formal384b.H12One.AnyFrame.solve
