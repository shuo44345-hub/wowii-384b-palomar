module

public import H12OneContact
public import H12OneCut

@[expose] public section

namespace Formal384b.H12All
open H12Two (Physical internalSupport)
open H12One (Frame Lone singleGate)
variable {n : Nat} {G : Graph n}

theorem one {A : Physical G} (L : Lone A) (z : Fin n)
    (hz : z ∉ A.H) (sz : G.adj A.s z = true) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 :=
  L.seven (fun F => F.solve) z hz sz

/-- Uniform high-set theorem. No assumption on the number of cubic
    neighbors, port geometry, or relabeling of the residual graph. -/
theorem highSet (A : Physical G) (pos : 0 < G.trianglesAt A.s) (z : Fin n)
    (hz : z ∉ A.H) (sz : G.adj A.s z = true) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 :=
  H12One.allPhysical A (fun F => F.solve) pos z hz sz

theorem actualHighTwelve (G : Graph n) (s z : Fin n)
    (high : G.highCount = 12) (hs : 3 ≤ G.degree s) (hz : G.degree z ≤ 2)
    (sz : G.adj s z = true) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : ∀ a, 3 ≤ G.degree a → ∀ b, G.degree b ≤ 2 → G.adj a b = true → a = s)
    (edge : internalSupport G) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 :=
  H12One.allActual G (fun F => F.solve) s z high hs hz sz q zero only edge

/-- Connected original graph. Internal triangle support is a distinct
    physical hypothesis, not inferred from low-site ranks. -/
theorem connectedHighTwelve (G : Graph n)
    (con : Connected G) (high : G.highCount = 12) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : singleGate G) (edge : internalSupport G) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 :=
  H12One.connectedOfCut G (fun F => F.solve) con high q zero only edge

#print axioms Formal384b.H12All.one
#print axioms Formal384b.H12All.highSet
#print axioms Formal384b.H12All.actualHighTwelve
#print axioms Formal384b.H12All.connectedHighTwelve
end Formal384b.H12All
