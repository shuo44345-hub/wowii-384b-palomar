module

public import H11FiveChoiceDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n} {F : Physical G}

theorem originalOfFiveClique (A : Frame F) (Q : FiveClique F) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  obtain ⟨f,fc,L,sub,two,guard⟩ := Q.chooseSide A
  let R := Q.C.erase f \ L
  let X := FiveClique.threats F f
  have rsub : R ⊆ Q.C.erase f := Finset.sdiff_subset
  have size : R.card = 2 := by
    unfold R
    rw [Finset.card_sdiff_of_subset sub,Finset.card_erase_of_mem fc,Q.five,two]
  have inside : Q.C.erase f ⊆ F.U.erase f := by
    intro y hy
    obtain ⟨yf,yc⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_erase.mpr ⟨yf,Q.sub yc⟩
  have xIn : X ⊆ F.U.erase f := by
    intro x hx
    obtain ⟨xu,_,xf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_erase.mpr ⟨edgeNe G xf,xu⟩
  have dis : Disjoint L (R ∪ X) := by
    apply Finset.disjoint_left.mpr
    intro y yl hy
    rcases Finset.mem_union.mp hy with yr | yx
    · exact (Finset.mem_sdiff.mp yr).2 yl
    · exact Q.outside f y yx (Finset.mem_erase.mp (sub yl)).2
  have onL (x : Fin n) (xc : x ∈ Q.C) (xl : x ∉ L) : Guards G F.s L x := by
    apply collectedGuards F x L L two.ge
    intro y yl
    exact ⟨Q.complete x xc y (Finset.mem_erase.mp (sub yl)).2 (fun e => xl (e.symm ▸ yl)),Or.inr yl⟩
  have onR (x : Fin n) (xc : x ∈ Q.C) (xr : x ∉ R) : Guards G F.s (R ∪ X) x := by
    apply collectedGuards F x _ R size.ge
    intro y yr
    exact ⟨Q.complete x xc y (Finset.mem_erase.mp (rsub yr)).2
      (fun e => xr (e.symm ▸ yr)),Or.inr (Finset.mem_union.mpr (Or.inl yr))⟩
  have noF : f ∉ Q.C.erase f := Finset.notMem_erase _ _
  refine originalOfPinSplit A f (Q.sub fc) ⟨L,R ∪ X,
    Finset.Subset.trans sub inside,Finset.union_subset (Finset.Subset.trans rsub inside) xIn,
    dis,?_,?_,onL f fc (fun h => noF (sub h)),onR f fc (fun h => noF (rsub h)),?_⟩
  · intro x xl
    exact onR x (Finset.mem_erase.mp (sub xl)).2 (fun h => (Finset.mem_sdiff.mp h).2 xl)
  · intro x hx
    rcases Finset.mem_union.mp hx with xr | xt
    · exact onL x (Finset.mem_erase.mp (rsub xr)).2 (Finset.mem_sdiff.mp xr).2
    · exact collectedGuards F x L L two.ge (fun y yl => ⟨guard x xt y yl,Or.inr yl⟩)
  · intro x xu _ xf _ deg
    exact Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨xu,deg,xf⟩)))

theorem originalOfFourInLink (A : Frame F) (f : Fin n) (fu : f ∈ F.U)
    (C : Finset (Fin n)) (sub : C ⊆ nbr G F.U f) (four : C.card = 4)
    (complete : Link.Complete G C) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  have link (x : Fin n) (hx : x ∈ C) : G.adj f x = true := (Finset.mem_filter.mp (sub hx)).2
  have out : f ∉ C := fun h => edgeNe G (link f h) rfl
  refine originalOfFiveClique A ⟨insert f C,?_,?_,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with eq | zc
    · exact eq.symm ▸ fu
    · exact (Finset.mem_filter.mp (sub zc)).1
  · rw [Finset.card_insert_of_notMem out,four]
  · intro x hx y hy xy
    rcases Finset.mem_insert.mp hx with xf | xc
    · subst x
      rcases Finset.mem_insert.mp hy with yf | yc
      · exact False.elim (xy yf.symm)
      · exact link y yc
    · rcases Finset.mem_insert.mp hy with yf | yc
      · subst y
        exact (G.symm _ _).trans (link x xc)
      · exact complete x xc y yc xy

theorem nativeFiveClique (P : LoneTipPair G) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (C : Finset (Fin n)) (off : P.hub ∉ C) (five : C.card = 5)
    (complete : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have sub : C ⊆ (physicalOfLone P h).U := by
    intro x hx
    have lower := degreeLower G x (C.erase x) (fun y hy =>
      complete x hx y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm)
    rw [Finset.card_erase_of_mem hx,five] at lower
    exact Finset.mem_erase.mpr ⟨fun e => off (e ▸ hx),(memHigh G x).mpr (by omega)⟩
  obtain ⟨S,ok,seven,gm⟩ := originalOfFiveClique (frameOfLone P q h) ⟨C,sub,five,complete⟩
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms originalOfFiveClique
#print axioms originalOfFourInLink
#print axioms nativeFiveClique
end Formal384b.H11SinglePendant
