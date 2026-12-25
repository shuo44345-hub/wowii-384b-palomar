module

public import HAnyLayout

@[expose] public section

namespace Formal384b.HubFork.Layout
open EdgeSplit (Cross Two)
variable {n : Nat} {G : Graph n} (L : Layout G)

/-- Supply the extra crossing at q. If p and r coincide the colors
    of p and t are fixed and opposite. Two choices always suffice.
    Otherwise avoid p, leaving the second pair freely orientable. -/
theorem pick :
    ∃ A : Sprout G L.s L.q L.p false, A.S ⊆ L.W ∧
      (L.p ∈ A.S → A.c L.p = true) ∧ (L.p = L.r → L.t ∈ A.S → A.c L.t = false) ∧
      (L.r ∈ A.S → L.t ∈ A.S → False) := by
  let U := insert L.q L.dark
  have zone : Zone G L.s L.W U L.q L.p := L.singleZone
  have ro : L.r ∉ U := by simp [U,L.qr.symm,L.darkOff L.mr]
  have to' : L.t ∉ U := by simp [U,L.qt.symm,L.darkOff L.mt]
  have h := (zone.options false).offers (Finset.Subset.refl _)
    (fun _ i => (Finset.mem_sdiff.mp i).2)
    (Finset.mem_sdiff.mpr ⟨L.rw,ro⟩) (Finset.mem_sdiff.mpr ⟨L.tw,to'⟩) L.rt
  obtain ⟨X,xb,two,f,offer⟩ := h
  have choice : ∃ v ∈ X, (L.p = v → f = true) ∧ (L.p = L.r → L.t = v → f = false) := by
    by_cases fixed : L.p = L.r
    · cases f with
      | true =>
        obtain ⟨v,hv,ne⟩ := another X two L.t
        exact ⟨v,hv,fun _ => rfl,fun _ e => False.elim (ne e.symm)⟩
      | false =>
        obtain ⟨v,hv,ne⟩ := another X two L.p
        exact ⟨v,hv,fun e => False.elim (ne e.symm),fun _ _ => rfl⟩
    obtain ⟨v,hv,ne⟩ := another X two L.p
    exact ⟨v,hv,fun e => False.elim (ne e.symm),fun e => False.elim (fixed e)⟩
  obtain ⟨v,vx,cp,ct⟩ := choice
  obtain ⟨A,sub,av⟩ := offer v vx
  have named (i) (io : i ∉ U) (is' : i ∈ A.S) : i = v :=
    (Finset.mem_insert.mp (sub is')).resolve_right io
  have val (i) (io : i ∉ U) (is' : i ∈ A.S) : A.c i = f := by
    have eq := named i io is'
    rw [eq]
    exact av (eq ▸ is')
  refine ⟨A,sub.trans (Finset.insert_subset (Finset.mem_sdiff.mp (xb vx)).1 zone.sub),
    fun ps => (val _ zone.avoid ps).trans (cp (named _ zone.avoid ps)),
    fun pr ts => (val _ to' ts).trans (ct pr (named _ to' ts)),?_⟩
  exact fun rs ts => L.rt ((named _ ro rs).trans (named _ to' ts).symm)

theorem single (mode : L.p = L.r ∨ G.adj L.p L.q = true) : L.Partial := by
  obtain ⟨A,sub,cp,ct,apart⟩ := L.pick
  let S := insert L.p A.S
  let d : VertexSet n := fun i => if i = L.p then true else A.c i
  have dp : d L.p = true := by simp [d]
  have same (i) (hi : i ∈ A.S) : d i = A.c i := by
    by_cases ip : i = L.p
    · subst i; exact dp.trans (cp hi).symm
    simp [d,ip]
  have dq : d L.q = false := (same _ A.root).trans A.color
  have inc : A.S ⊆ S := Finset.subset_insert _ _
  have ps : L.p ∈ S := Finset.mem_insert_self _ _
  have qs := inc A.root
  refine ⟨S,Finset.insert_subset L.pw sub,d,ps,qs,dp,dq,?_,?_⟩
  · intro rs ts
    have ta := (Finset.mem_insert.mp ts).resolve_left L.pt.symm
    have rp := (Finset.mem_insert.mp rs).resolve_right (fun h => apart h ta)
    rw [rp,dp,same _ ta,ct rp.symm ta]
    decide
  intro i hi ir _
  rcases Finset.mem_insert.mp hi with ip|ia
  · subst i
    have pq := mode.resolve_left ir
    exact Or.inr ⟨L.mp,L.q,qs,pq,by rw [dp,dq]; decide⟩
  by_cases iq : i = L.q
  · subst i
    obtain ⟨j,cj,jp⟩ := A.first
    have hit := cj.change A.root inc same
    rcases L.split with ⟨mark,_⟩|⟨_,pq⟩
    · exact Or.inr ⟨mark,j,hit⟩
    exact Or.inl ⟨j,L.p,jp,hit,ps,(G.symm _ _).trans pq,by rw [dq,dp]; decide⟩
  exact (A.ready i ia iq).change ia inc same

#print axioms Formal384b.HubFork.Layout.pick
#print axioms Formal384b.HubFork.Layout.single
end Formal384b.HubFork.Layout
