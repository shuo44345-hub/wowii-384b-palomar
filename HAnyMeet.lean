module

public import HAnyLayout

@[expose] public section

namespace Formal384b.HubFork
open EdgeSplit (Walk distinct)
open H12One (Trail beforeEnd)
variable {n : Nat} {G : Graph n} {p q u v : Fin n} {S T : Finset (Fin n)} {c : VertexSet n}

theorem penultimate (w : Walk G p c S q) (pq : p ≠ q) :
    ∃ T u, T ⊆ S ∧ Walk G p c T u ∧ q ∉ T ∧ G.adj u q = true ∧ c u ≠ c q := by
  cases w with
  | start => exact False.elim (pq rfl)
  | step prev fresh edge diff =>
    exact ⟨_,_,Finset.subset_insert _ _,prev,fresh,edge,diff⟩

theorem lastStep (w : Walk G p c S u) (cp : c p = true) (cu : c u = true)
    (out : q ∉ S) (uq : G.adj u q = true) (sub : insert q S ⊆ T) :
    ∃ R ⊆ T, ∃ d : VertexSet n, Walk G p d R q ∧ d p = true ∧ d q = false := by
  obtain ⟨d,step,old,last⟩ := w.extend out uq
  exact ⟨_,sub,d,step,(old _ w.first).trans cp,by simp [last,cu]⟩

/-- A triangle on the last edge reverses parity. If the third site
    was already present, take the prefix to it and choose between the
    one-edge and two-edge endings instead of demanding a fresh detour. -/
theorem detour (w : Walk G p c S u) (cp : c p = true) (cu : c u = false)
    (out : q ∉ S) (uq : G.adj u q = true)
    (uv : G.adj u v = true) (qv : G.adj q v = true) :
    ∃ R ⊆ insert q (insert v S), ∃ d : VertexSet n, Walk G p d R q ∧ d p = true ∧ d q = false := by
  have vq := (G.symm _ _).trans qv
  by_cases vs : v ∈ S
  · obtain ⟨P,ps,path,uoff⟩ := beforeEnd w vs (distinct uv).symm
    have qoff : q ∉ P := fun h => out (ps h)
    have sub : insert q S ⊆ insert q (insert v S) :=
      Finset.insert_subset (Finset.mem_insert_self _ _)
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    by_cases cv : c v = true
    · exact lastStep path cp cv qoff vq
        ((Finset.insert_subset (Finset.mem_insert_self _ _) (ps.trans (Finset.subset_insert _ _))).trans sub)
    obtain ⟨d,more,old,last⟩ := path.extend uoff ((G.symm _ _).trans uv)
    have us : insert u P ⊆ S := Finset.insert_subset w.last ps
    exact lastStep more ((old _ path.first).trans cp) (by simp [last,Bool.eq_false_iff.mpr cv])
      (fun h => out (us h)) uq
      ((Finset.insert_subset (Finset.mem_insert_self _ _) (us.trans (Finset.subset_insert _ _))).trans sub)
  obtain ⟨d,more,old,last⟩ := w.extend vs uv
  exact lastStep more ((old _ w.first).trans cp) (by simp [last,cu])
    (by simp [distinct qv,out]) vq (Finset.Subset.refl _)

namespace Layout
variable (L : Layout G)

def band := insert L.p (insert L.q L.dark)
def Joined := ∃ S ⊆ L.band, Trail G L.p S L.q

theorem bandSub : L.band ⊆ L.W :=
  Finset.insert_subset L.pw (Finset.insert_subset L.qw (Finset.filter_subset _ _))

theorem rOff (different : L.p ≠ L.r) : L.r ∉ L.band := by
  simp [band,different.symm,L.qr.symm,L.darkOff L.mr]

theorem tOff : L.t ∉ L.band := by
  simp [band,L.pt.symm,L.qt.symm,L.darkOff L.mt]

theorem onWalk (mq : G.adj L.s L.q = true)
    (w : Walk G L.p c S L.q) (sw : S ⊆ L.W) (cp : c L.p = true) (cq : c L.q = false)
    (atMost : L.r ∈ S → L.t ∈ S → False) : L.Partial := by
  refine ⟨S,sw,c,w.first,w.last,cp,cq,fun r t => False.elim (atMost r t),?_⟩
  intro i hi _ _
  by_cases ip : i = L.p
  · subst i; exact Or.inr ⟨L.mp,w.toFirst L.pq.symm⟩
  by_cases iq : i = L.q
  · subst i; exact Or.inr ⟨mq,w.toLast L.pq.symm⟩
  exact Or.inl (w.interior hi ip iq)

theorem meet (different : L.p ≠ L.r) (mq : G.adj L.s L.q = true)
    (nonedge : G.adj L.p L.q = false) (join : L.Joined) : L.Partial := by
  obtain ⟨S,sub,path⟩ := join
  obtain ⟨c,w,cp⟩ := path.bright
  by_cases cq : c L.q = false
  · exact L.onWalk mq w (sub.trans L.bandSub) cp cq
      (fun r _ => L.rOff different (sub r))
  obtain ⟨T,u,ts,prev,qout,uq,diff⟩ := penultimate w L.pq
  have cu : c u = false := by
    have trueQ : c L.q = true := by cases h : c L.q <;> first | rfl | exact False.elim (cq h)
    rw [trueQ] at diff
    exact Bool.eq_false_iff.mpr diff
  have up : u ≠ L.p := by
    intro eq
    subst u
    rw [nonedge] at uq
    contradiction
  have unlit : u ∈ L.dark :=
    (Finset.mem_insert.mp ((Finset.mem_insert.mp (sub (ts prev.last))).resolve_left up)).resolve_left
      (distinct uq)
  obtain ⟨uw,off⟩ := Finset.mem_filter.mp unlit
  obtain ⟨v,vw,uv,qv⟩ := L.support u uw (distinct uq) off L.q L.qw uq
  obtain ⟨R,rs,d,new,dp,dq⟩ := detour prev cp cu qout uq uv qv
  have contain : R ⊆ insert v L.band :=
    rs.trans (Finset.insert_subset (Finset.mem_insert_of_mem (sub w.last))
      (Finset.insert_subset (Finset.mem_insert_self _ _) ((ts.trans sub).trans (Finset.subset_insert _ _))))
  refine L.onWalk mq new (contain.trans (Finset.insert_subset vw L.bandSub)) dp dq ?_
  intro rr tr
  have rv := (Finset.mem_insert.mp (contain rr)).resolve_right (L.rOff different)
  have tv := (Finset.mem_insert.mp (contain tr)).resolve_right L.tOff
  exact L.rt (rv.trans tv.symm)

#print axioms Formal384b.HubFork.Layout.meet
end Layout
end Formal384b.HubFork
