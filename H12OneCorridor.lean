module

public import H12OnePaths

@[expose] public section

namespace Formal384b.H12One
open EdgeSplit
variable {n : Nat} {G : Graph n} {a b x y z u v : Fin n}
  {S T W P Q J : Finset (Fin n)}

theorem Link.thread (l : Link G W a b x y) (p : Trail G x S y)
    (sep : ∀ i ∈ S, i ∈ W → i = x ∨ i = y)
    (rj : W ⊆ J) (sj : S ⊆ J) :
    ∃ T, T ⊆ J ∧ Trail G a T b ∧ S ⊆ T := by
  obtain ⟨A,B,aa,bb,pa,pb,apart⟩ := l
  have h : Trail G a (A ∪ S) y := pa.cat p (by
    intro i iS iA
    exact (sep i iS (aa iA)).resolve_right (fun h => apart i iA (h.symm ▸ pb.last)))
  refine ⟨_,Finset.union_subset (Finset.union_subset (Finset.Subset.trans aa rj) sj)
    (Finset.Subset.trans bb rj),h.cat pb.rev ?_,
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left⟩
  intro i iB hi
  rcases Finset.mem_union.mp hi with iA|iS
  · exact False.elim (apart i iA iB)
  exact (sep i iS (bb iB)).resolve_left (fun e => apart i (e.symm ▸ pa.last) iB)

theorem Pair.thread (l : Pair G W a b x y) (p : Trail G x S y)
    (sep : ∀ i ∈ S, i ∈ W → i = x ∨ i = y)
    (rj : W ⊆ J) (sj : S ⊆ J) :
    ∃ T, T ⊆ J ∧ Trail G a T b ∧ S ⊆ T := by
  rcases l with h|h
  · exact h.thread p sep rj sj
  obtain ⟨T,tj,q,st⟩ := h.thread p sep rj sj
  exact ⟨T,tj,q.rev,st⟩

namespace Frame
variable (F : Frame G)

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

end Frame
#print axioms Formal384b.H12One.Frame.link
#print axioms Formal384b.H12One.Frame.separate
end Formal384b.H12One
