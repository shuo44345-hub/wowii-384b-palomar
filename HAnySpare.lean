module

public import HAnyAll

@[expose] public section

namespace Formal384b.HubPath
open H12Trim (Rigid restrict)
open H12Two (neigh)
open H11SinglePendant (actualHigh actualHighCard memHigh)
variable {n : Nat} {G : Graph n} {H : Finset (Fin n)}

/-- The original rank-one site was high, and had no low neighbor.
    It had a genuine extra edge, absent from the triangle core. -/
theorem spare (A : Rigid G H) (x : Fin n) (xh : x ∈ H) (hi : 3 ≤ G.degree x)
    (one : G.trianglesAt x = 1) (closed : ∀ y, G.adj x y = true → y ∈ H) :
    ∃ w ∈ H, G.adj x w = true ∧ (restrict G H).adj x w ≠ true := by
  have orig := H12Bare.internal_degree G H x closed
  have two := A.atOne x xh one
  by_contra none
  have sub : neigh G x H ⊆ neigh (restrict G H) x H := by
    intro w hw
    obtain ⟨wh,xw⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨wh,?_⟩
    by_contra no
    exact none ⟨w,wh,xw,no⟩
  have bad := Finset.card_le_card sub
  rw [H12Two.sizeNeigh,H12Two.sizeNeigh,orig,two] at bad
  omega

/-- The extra edge really is unsupported in the original graph,
    not merely unsupported inside a particular induced subgraph. -/
theorem unsupported (G : Graph n) (con : Connected G) (high : 0 < G.highCount)
    (q : G.highCount+1 ≤ triangleValueCount G)
    (low : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) :
    ∃ x w, 3 ≤ G.degree x ∧ 3 ≤ G.degree w ∧ G.adj x w = true ∧
      ∀ t, G.adj x t = true → G.adj w t ≠ true := by
  obtain ⟨x,xh,one,closed⟩ := obstruction G con high q low (fun S => bad S.2.2)
  have A := rigid G (actualHigh G) (by rw [actualHighCard]; exact q)
    (fun v hv => low v (by rw [memHigh] at hv; omega))
  obtain ⟨w,wh,xw,nw⟩ := spare A x ((memHigh G x).mpr xh) xh one
    (fun y h => (memHigh G y).mpr (closed y h))
  exact ⟨x,w,xh,(memHigh G w).mp wh,xw,fun t xt wt =>
    nw (H12Trim.keep G (actualHigh G) xw ((memHigh G t).mpr (closed t xt)) xt wt)⟩

#print axioms Formal384b.HubPath.spare
#print axioms Formal384b.HubPath.unsupported
end Formal384b.HubPath
