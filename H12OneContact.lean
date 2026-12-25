module

public import H12OneTransfer

@[expose] public section

namespace Formal384b.H12One
open H12Two (internalSupport)
open H11SinglePendant (actualHigh actualHighCard memHigh)
variable {n : Nat}

/-- A high-low contact is forced in a connected graph: there are twelve
    high sites, but the rank count forces a thirteenth vertex. -/
theorem crossing (G : Graph n) (con : Connected G) (high : G.highCount = 12)
    (q : 13 ≤ triangleValueCount G) :
    ∃ s z, 3 ≤ G.degree s ∧ G.degree z ≤ 2 ∧ G.adj s z = true := by
  let H := actualHigh G
  have twelve : H.card = 12 := (actualHighCard G).trans high
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  have existsLow : ∃ z, z ∉ H := by
    by_contra none
    have eq : H = Finset.univ := by
      ext v
      exact iff_of_true (by by_contra no; exact none ⟨v,no⟩) (Finset.mem_univ v)
    have bound := triangleValueCount_le G
    rw [eq,Finset.card_univ,Fintype.card_fin] at twelve
    omega
  obtain ⟨z,hz⟩ := existsLow
  by_contra none
  have closed (u) (hu : u ∈ H) (v) (e : G.adj u v = true) : v ∈ H := by
    by_contra off
    have low : G.degree v ≤ 2 := by
      change v ∉ actualHigh G at off
      rw [memHigh] at off
      omega
    exact none ⟨u,v,(memHigh G u).mp hu,low,e⟩
  have stay (u v) (path : Reach G u v) : u ∈ H → v ∈ H := by
    induction path with
    | refl => exact id
    | step _ edge ih => exact fun hu => closed _ (ih hu) _ edge
  exact hz (stay a z (con a z) ha)

/-- At most one high site touches the low set. There is no designated
    hub, no named cubic, and no precomputed external neighbor. -/
def singleGate (G : Graph n) : Prop :=
  ∀ a b c d, 3 ≤ G.degree a → G.degree b ≤ 2 → G.adj a b = true →
    3 ≤ G.degree c → G.degree d ≤ 2 → G.adj c d = true → a = c

theorem connectedOfCut (G : Graph n) (solve : ∀ F : Frame G, F.Target)
    (con : Connected G) (high : G.highCount = 12) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : singleGate G) (edge : internalSupport G) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  obtain ⟨s,z,hs,hz,sz⟩ := crossing G con high q
  exact allActual G solve s z high hs hz sz q zero
    (fun a ha b hb ab => only a b s z ha hb ab hs hz sz) edge

#print axioms Formal384b.H12One.crossing
#print axioms Formal384b.H12One.connectedOfCut
end Formal384b.H12One
