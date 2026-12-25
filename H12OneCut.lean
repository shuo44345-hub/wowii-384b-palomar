module

public import H12OneArms
public import H12OneComplete

@[expose] public section

namespace Formal384b.H12One.Frame
open EdgeSplit
variable {n : Nat} {G : Graph n} (F : Frame G)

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

#print axioms Formal384b.H12One.Frame.solve
end Formal384b.H12One.Frame
