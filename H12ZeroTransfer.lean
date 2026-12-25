module

public import H12Hub
public import H12ZeroStructure
public import H12MergedTransfer

@[expose] public section

namespace Formal384b.H12MergedOriginal
open H11Rank (degreeOn Supported)
open H12Hub (link anchors)
open H12ZeroStructure (positiveRanks supported residualDegree)
variable {n : Nat}

/-- Only the link must have injective true ranks. The residual degree
    test is on H without the hub, and support is local to the stars in use. -/
theorem sevenByLink (proof : FiniteKeeper) (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (twelve : H.card = 12) (hz : z ∉ H) (sz : G.adj s z = true)
    (pos : 0 < G.trianglesAt s)
    (inj : Set.InjOn G.trianglesAt (↑(link G H s) : Set (Fin n)))
    (supS : Supported G H s) (sup : ∀ x ∈ link G H s, Supported G H x)
    (mn : ∀ x ∈ H.erase s, 3 ≤ degreeOn G (H.erase s) x) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  obtain ⟨a,ha,b,hb,sa,sb,ab,gt⟩ := anchors G H s hs pos inj supS sup
  exact sevenFromStrict proof G H s z a b hs twelve hz sz ha hb sa sb ab mn gt

/-- The normalized zero-cubic branch. The high-rank gap and all
    triangle support and residual-degree conditions are derived here. -/
theorem sevenByQ13 (proof : FiniteKeeper) (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (twelve : H.card = 12) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (many : ∀ x ∈ H.erase s, 3 ≤ degreeOn G H x)
    (noCubic : ∀ x ∈ H.erase s, G.adj s x = true → degreeOn G H x ≠ 3) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  obtain ⟨inj,pos⟩ := positiveRanks G H (by omega) zero
  have localInj : Set.InjOn G.trianglesAt (↑(link G H s) : Set (Fin n)) := by
    intro x hx y hy same
    exact inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 same
  exact sevenByLink proof G H s z hs twelve hz sz (pos s hs) localInj
    (supported G H zero s) (fun x _ => supported G H zero x)
    (residualDegree G H s hs many noCubic)

#print axioms Formal384b.H12MergedOriginal.sevenByLink
#print axioms Formal384b.H12MergedOriginal.sevenByQ13
end Formal384b.H12MergedOriginal
