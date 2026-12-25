module

public import H12TwoPhysical
public import H12ZeroStructure

@[expose] public section

namespace Formal384b.H12Trim
open H11Rank (degreeOn Supported)
variable {n : Nat}

/-- Only a high-high edge can be removed. All original low rows and
    all actual edges to the low sites are preserved, without contraction. -/
def restrict (G : Graph n) (H : Finset (Fin n)) : Graph n where
  adj x y :=
    if x ∈ H ∧ y ∈ H then
      if ∃ w ∈ H, G.adj x w = true ∧ G.adj y w = true then G.adj x y else false
    else G.adj x y
  symm x y := by simp only [and_comm,G.symm x y]
  loopless x := by simp [G.loopless]

theorem original (G : Graph n) (H : Finset (Fin n)) {x y : Fin n}
    (xy : (restrict G H).adj x y = true) : G.adj x y = true := by
  simp only [restrict] at xy
  split at xy
  · split at xy
    · exact xy
    · contradiction
  · exact xy

theorem lowRow (G : Graph n) (H : Finset (Fin n)) {x : Fin n} (hx : x ∉ H) :
    (restrict G H).adj x = G.adj x := by
  funext y
  simp [restrict,hx]

theorem external (G : Graph n) (H : Finset (Fin n)) {y : Fin n} (hy : y ∉ H)
    (x : Fin n) : (restrict G H).adj x y = G.adj x y := by simp [restrict,hy]

theorem lowDegree (G : Graph n) (H : Finset (Fin n)) {x : Fin n} (hx : x ∉ H) :
    (restrict G H).degree x = G.degree x := by simp only [Graph.degree,lowRow G H hx]

theorem keep (G : Graph n) (H : Finset (Fin n)) {x y w : Fin n}
    (xy : G.adj x y = true) (wh : w ∈ H) (xw : G.adj x w = true) (yw : G.adj y w = true) :
    (restrict G H).adj x y = true := by
  have yes : ∃ z ∈ H, G.adj x z = true ∧ G.adj y z = true := ⟨w,wh,xw,yw⟩
  simp only [restrict,if_pos yes,xy,ite_self]

theorem supportedEdges (G : Graph n) (H : Finset (Fin n)) (u : Fin n) (uh : u ∈ H)
    (v : Fin n) (vh : v ∈ H) (uv : (restrict G H).adj u v = true) :
    ∃ w ∈ H, (restrict G H).adj u w = true ∧ (restrict G H).adj v w = true := by
  have old := original G H uv
  have e : ∃ w ∈ H, G.adj u w = true ∧ G.adj v w = true := by
    by_contra none
    simp [restrict,uh,vh,none] at uv
  obtain ⟨w,wh,uw,vw⟩ := e
  exact ⟨w,wh,keep G H uw vh old ((G.symm _ _).trans vw),
    keep G H vw uh ((G.symm _ _).trans old) ((G.symm _ _).trans uw)⟩

theorem carrySupport (G : Graph n) (H : Finset (Fin n)) (u : Fin n)
    (sup : Supported G H u) : Supported (restrict G H) H u := by
  intro v w a b c
  exact sup v w (original G H a) (original G H b) (original G H c)

/-- Removing unsupported edges preserves every true triangle count.
    The support condition prevents a cut high edge from being part of
    any triangle with a low third vertex. -/
theorem rank (G : Graph n) (H : Finset (Fin n)) (sup : ∀ v ∈ H, Supported G H v)
    (u : Fin n) : (restrict G H).trianglesAt u = G.trianglesAt u := by
  let T := restrict G H
  have preserve (x y z : Fin n) (xy : G.adj x y = true)
      (xz : G.adj x z = true) (yz : G.adj y z = true) :
      T.adj x y = true := by
    by_cases xh : x ∈ H
    · have zh := sup x xh z y xz xy ((G.symm _ _).trans yz)
      exact keep G H xy zh xz yz
    · exact (congrFun (lowRow G H xh) y).trans xy
  have row (x y : Fin n) :
      (decide (x.val < y.val) && T.adj u x && T.adj u y && T.adj x y) =
      (decide (x.val < y.val) && G.adj u x && G.adj u y && G.adj x y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨⟨lt,a⟩,b⟩,c⟩
      exact ⟨⟨⟨lt,original G H a⟩,original G H b⟩,original G H c⟩
    · rintro ⟨⟨⟨lt,a⟩,b⟩,c⟩
      exact ⟨⟨⟨lt,preserve _ _ _ a b c⟩,preserve _ _ _ b a ((G.symm _ _).trans c)⟩,
        preserve _ _ _ c ((G.symm _ _).trans a) ((G.symm _ _).trans b)⟩
  change T.trianglesAt u = _
  unfold Graph.trianglesAt
  simp only [row]

theorem spectrum (G : Graph n) (H : Finset (Fin n)) (sup : ∀ v ∈ H, Supported G H v) :
    triangleValueCount (restrict G H) = triangleValueCount G := by
  simp only [triangleValueCount,funext (rank G H sup)]

theorem liftOmission (G : Graph n) (H : Finset (Fin n)) (O : VertexSet n)
    (ok : Omittable (restrict G H) O) : Omittable G O := by
  intro v hv
  obtain ⟨x,y,ne,a,b,c,d⟩ := ok v hv
  exact ⟨x,y,ne,original G H a,original G H b,c,d⟩

#print axioms Formal384b.H12Trim.supportedEdges
#print axioms Formal384b.H12Trim.rank
#print axioms Formal384b.H12Trim.spectrum
#print axioms Formal384b.H12Trim.liftOmission
end Formal384b.H12Trim
