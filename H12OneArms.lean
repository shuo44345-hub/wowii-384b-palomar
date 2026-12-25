module

public import H12OneRank

@[expose] public section

namespace Formal384b.H12One.Frame
open EdgeSplit H12Two H11Rank
variable {n : Nat} {G : Graph n} {x y r t : Fin n} {S T : Finset (Fin n)}
  {c : VertexSet n} (F : Frame G)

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

#print axioms Formal384b.H12One.Frame.twoArms
end Formal384b.H12One.Frame
