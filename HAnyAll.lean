module

public import HAnyPorts
public import HAnyActual

@[expose] public section

namespace Formal384b.HubPath
open HubFork (Physical)
open H11Rank (degreeOn)
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H12Trim (restrict)
variable {n : Nat} {G : Graph n}

/-- Arbitrary-order two-cubic case. This case needs no outside
    neighbor for the hub: the hub is retained on both sides. -/
theorem fork (A : Physical G) (two : ¬ AtMostOne G A.H A.s)
    (cap : triangleValueCount G ≤ A.H.card+1) : Success G A.H.card := by
  have pair : ∃ x y, Cubic G A.H A.s x ∧ Cubic G A.H A.s y ∧ x ≠ y := by
    by_contra no
    apply two
    intro x cx y cy
    by_contra ne
    exact no ⟨x,y,cx,cy,Ne.symm ne⟩
  obtain ⟨x,y,cx,cy,ne⟩ := pair
  obtain ⟨T⟩ := A.orient x y cx.1 cy.1 ne cx.2.1 cy.2.1 cx.2.2 cy.2.2
  obtain ⟨N⟩ := T.names
  exact N.intake.success cap

theorem paidAll (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : H.card+1 ≤ triangleValueCount G)
    (low : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (mn : ∀ v ∈ H.erase s, 3 ≤ degreeOn G H v)
    (edge : Paid G H) : Success G H.card := by
  by_cases one : AtMostOne G H s
  · exact paid G H s z hs hz sz q low mn edge one
  let A : Physical G := ⟨⟨H,s,hs,mn,rigid G H q low⟩,edge⟩
  exact fork A one (H12Bare.count_le G H low)

/-- No supported-edge, single-contact, degree-floor, cubic, or order
    assumption on the graph. H need not be its actual high roster. -/
theorem regular (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : H.card+1 ≤ triangleValueCount G)
    (low : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (hi : ∀ v ∈ H.erase s, G.trianglesAt v ≠ 1) : Success G H.card := by
  have A := rigid G H q low
  have mn (v) (vk : v ∈ H.erase s) : 3 ≤ degreeOn (restrict G H) H v :=
    A.restrictTo.minThree v (Finset.mem_erase.mp vk).2
      (fun e => hi v vk ((H12Trim.rank G H A.sup v).symm.trans e))
  have eq := H12Trim.spectrum G H A.sup
  apply fromRestriction G H (H12Bare.count_le G H low)
  exact paidAll (restrict G H) H s z hs hz ((H12Trim.external G H hz s).trans sz)
    (q.trans eq.ge) (fun v hv => (H12Trim.rank G H A.sup v).trans (low v hv))
    mn (H12Trim.supportedEdges G H)

theorem obstruction (G : Graph n) (con : Connected G) (high : 0 < G.highCount)
    (q : G.highCount+1 ≤ triangleValueCount G)
    (low : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (bad : ¬ Success G G.highCount) :
    ∃ x, 3 ≤ G.degree x ∧ G.trianglesAt x = 1 ∧
      ∀ y, G.adj x y = true → 3 ≤ G.degree y := by
  rcases dichotomy G con high q low bad with found|⟨s,z,hs,hz,sz,large,_⟩
  · exact found
  have zoff : z ∉ actualHigh G := by rw [memHigh]; omega
  exfalso
  apply bad
  rw [← actualHighCard]
  exact regular G (actualHigh G) s z ((memHigh G _).mpr hs) zoff sz
    (by rw [actualHighCard]; exact q)
    (fun v hv => low _ (by rw [memHigh] at hv; omega)) large

/-- Every actual high order. Rank one may be present at any high
    vertex that touches the low set. All other contacts are arbitrary. -/
theorem connected (G : Graph n) (con : Connected G) (high : 0 < G.highCount)
    (q : G.highCount+1 ≤ triangleValueCount G)
    (low : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (gate : ∀ x, 3 ≤ G.degree x → G.trianglesAt x = 1 →
      ∃ z, G.degree z ≤ 2 ∧ G.adj x z = true) : Success G G.highCount := by
  by_contra bad
  obtain ⟨x,xh,one,closed⟩ := obstruction G con high q low bad
  obtain ⟨z,hz,xz⟩ := gate x xh one
  have h := closed z xz
  omega

/-- In the full-spectrum one-leaf case only a rank-one vertex not
    incident with the leaf is exceptional. No connectedness or
    edge-support convention is required. -/
theorem fullLeaf (G : Graph n) (z : Fin n)
    (q : triangleValueCount G = n) (tip : G.degree z = 1)
    (rank : ∀ v, v ≠ z → G.adj z v = false → G.trianglesAt v ≠ 1) :
    Success G (n-1) := by
  let H := (Finset.univ : Finset (Fin n)).erase z
  have hc : H.card = n-1 := by simp [H]
  have low (v) (out : v ∉ H) : G.trianglesAt v = 0 := by
    have eq : v = z := by simpa [H] using out
    subst v
    have hi := G.two_mul_trianglesAt_le_degree_product z
    rw [tip] at hi
    omega
  have card : (Finset.univ.filter (fun i => G.adj z i = true)).card = 1 :=
    (EdgeSplit.degreeEq G z).symm.trans tip
  obtain ⟨s,single⟩ := Finset.card_eq_one.mp card
  have adj (i) : G.adj z i = true ↔ i = s := by
    have m : i ∈ Finset.univ.filter (fun j => G.adj z j = true) ↔ i = s := by
      rw [single,Finset.mem_singleton]
    simpa using m
  have sz : G.adj s z = true := (G.symm _ _).trans ((adj s).mpr rfl)
  have hs : s ∈ H := Finset.mem_erase.mpr ⟨H12Two.edgeNe G sz,Finset.mem_univ _⟩
  have pos := z.isLt
  rw [← hc]
  apply regular G H s z hs (Finset.notMem_erase _ _) sz (by omega) low
  intro v vk
  obtain ⟨vs,vh⟩ := Finset.mem_erase.mp vk
  exact rank v (Finset.mem_erase.mp vh).1
    (Bool.eq_false_iff.mpr (fun h => vs ((adj _).mp h)))

#print axioms Formal384b.HubPath.fork
#print axioms Formal384b.HubPath.paidAll
#print axioms Formal384b.HubPath.regular
#print axioms Formal384b.HubPath.obstruction
#print axioms Formal384b.HubPath.connected
#print axioms Formal384b.HubPath.fullLeaf
end Formal384b.HubPath
