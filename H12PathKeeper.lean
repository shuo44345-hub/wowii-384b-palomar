module

public import H12PathColor
public import H12ZeroTransfer
public import H12BareLowDec12

@[expose] public section

/- Interface with the original H12 reductions. Only rankWitness is
   used from the finite-instance development: no rejection theorem,
   solver record, canonical ordering or certificate is needed. -/
namespace Formal384b.EdgeSplit
open H12Profile1026Emitter (V degree)
open H12ExactKeeperClauses (FiveKeep)

theorem keeperOfTriangle (G : Graph 11) (x y : V)
    (mn : ∀ i, 3 ≤ G.degree i) (ab : G.adj 0 1 = true)
    (ax : G.adj 0 x = true) (ay : G.adj 0 y = true) (xy : G.adj x y = true)
    (xb : x ≠ 1) (yb : y ≠ 1) : FiveKeep G.adj := by
  obtain ⟨D,small,anchor,hit⟩ := coverTriangleEdge G 0 1 x y mn ab ax ay xy xb yb
  obtain ⟨K,dk,_,card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ D)
    (show D.card ≤ 5 by omega) (by simp)
  let d : V → Bool := fun i => decide (i ∈ K)
  let L := (List.finRange 11).filter d
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange 11)
  have setL : L.toFinset = K := by ext i; simp [L,d]
  have size : L.length = 5 := by rw [← List.toFinset_card_of_nodup nd,setL,card]
  have kept (i : V) (h : i ∈ D) : d i = true := by simp [d,dk h]
  refine ⟨d,⟨size,anchor.imp (kept _) (kept _)⟩,?_⟩
  intro u hu
  have off : u ∉ D := by
    intro h
    rw [kept u h] at hu
    contradiction
  obtain ⟨v,hv,w,hw,ne,uv,uw⟩ := hit u off
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨v,w,lt,kept _ hv,kept _ hw,uv,uw⟩
  · exact ⟨w,v,gt,kept _ hw,kept _ hv,uw,uv⟩

theorem finiteKeeper : H12MergedOriginal.FiniteKeeper := by
  intro E sym loop adj mn gt
  let G : Graph 11 := ⟨E,sym,loop⟩
  have high (i : V) : 3 ≤ G.degree i := by
    rw [degreeEq]
    apply (mn i).trans
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  obtain ⟨x,y,_,xb,_,yb,_,ax,ay,xy,_⟩ := H12Merged.rankWitness E sym loop adj gt
  exact keeperOfTriangle G x y high adj ax ay xy xb yb

theorem zeroCore {n : Nat} : H12Bare.Core n :=
  H12MergedOriginal.sevenByQ13 finiteKeeper

theorem leafThirteen (G : Graph 13) (s z : Fin 13)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1) (sz : G.adj s z = true)
    (many : ∀ x, x ≠ z → x ≠ s → 3 ≤ G.degree x)
    (noCubic : ∀ x, G.adj s x = true → G.degree x ≠ 3) :
    (∃ D : VertexSet 13, TwoDominating G D ∧ cardinal D = 6) ∧
    gammaTwo G ≤ 13 - (triangleValueCount G + 1) / 2 :=
  H12Bare.one_leaf zeroCore G s z q leaf sz many noCubic

theorem actualHighTwelve {n : Nat} (G : Graph n) (s z : Fin n)
    (high : G.highCount = 12) (hs : 3 ≤ G.degree s) (hz : G.degree z ≤ 2)
    (sz : G.adj s z = true) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : ∀ x, 3 ≤ G.degree x → ∀ y, G.degree y ≤ 2 → G.adj x y = true → x = s)
    (noCubic : ∀ x, G.adj s x = true → G.degree x ≠ 3) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 :=
  H12Bare.with_high zeroCore G s z high hs hz sz q zero only noCubic

#print axioms keeperOfTriangle
#print axioms finiteKeeper
#print axioms zeroCore
#print axioms leafThirteen
#print axioms actualHighTwelve
end Formal384b.EdgeSplit