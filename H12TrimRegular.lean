module

public import H12TrimRoster
public import H12AllActual

@[expose] public section

namespace Formal384b.H12Trim
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H12Two (Physical)
variable {n : Nat} {G : Graph n} {H : Finset (Fin n)}

/-- Keep one real external link. All other external adjacencies can
    be arbitrary. The gated rank-one site, if any, needs no high-degree
    floor; every other high site keeps three supported neighbors. -/
theorem Rigid.seven (A : Rigid G H) (twelve : H.card = 12)
    (s z : Fin n) (hs : s ∈ H) (hz : z ∉ H) (sz : G.adj s z = true)
    (other : ∀ x ∈ H, x ≠ s → G.trianglesAt x ≠ 1) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  let T := restrict G H
  have lo (v) (hv : v ∈ H.erase s) : 3 ≤ H11Rank.degreeOn T H v := by
    obtain ⟨ne,vh⟩ := Finset.mem_erase.mp hv
    exact A.restrictTo.minThree v vh (fun e => other v vh ne ((rank G H A.sup v).symm.trans e))
  let F : Physical T := ⟨H,s,hs,twelve,lo,A.restrictTo.inj,A.restrictTo.sup,supportedEdges G H⟩
  obtain ⟨O,ok,size,_⟩ := H12All.highSet F (A.restrictTo.pos _ hs) z hz
    ((external G H hz s).trans sz)
  have om := liftOmission G H O ok
  have comp := cardinal_complement O
  have best := (gammaTwo_spec G).2 _ ((omittable_complement_iff G _).mp om)
  exact ⟨O,om,size,by omega⟩

def Goal (G : Graph n) : Prop :=
  (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2

theorem ofOmission (G : Graph n) (H : Finset (Fin n)) (twelve : H.card = 12)
    (low : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (seven : ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7) :
    Goal G := by
  obtain ⟨O,ok,card,bound⟩ := seven
  have cap := H12Bare.count_le G H low
  rw [twelve] at cap
  have comp := cardinal_complement O
  exact ⟨⟨complement O,(omittable_complement_iff G O).mp ok,by omega⟩,by omega⟩

/-- No supported-edge or single-gate assumption on the original G.
    A high site of rank one either does not exist or has a low neighbor. -/
theorem connectedRegular (G : Graph n) (con : Connected G) (high : G.highCount = 12)
    (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (gate : ∀ x, 3 ≤ G.degree x → G.trianglesAt x = 1 →
      ∃ y, G.degree y ≤ 2 ∧ G.adj x y = true) : Goal G := by
  let H := actualHigh G
  have twelve : H.card = 12 := (actualHighCard G).trans high
  have low (v) (hv : v ∉ H) : G.trianglesAt v = 0 := by
    change v ∉ actualHigh G at hv
    rw [memHigh] at hv
    exact zero v (by omega)
  have out (y) (hy : G.degree y ≤ 2) : y ∉ H := by
    intro h
    have p := (memHigh G _).mp h
    omega
  have A := rigidOfZero G H twelve q low
  apply ofOmission G H twelve low
  by_cases found : ∃ s ∈ H, G.trianglesAt s = 1
  · obtain ⟨s,sh,one⟩ := found
    obtain ⟨z,hz,sz⟩ := gate s ((memHigh G s).mp sh) one
    exact A.seven twelve s z sh (out z hz) sz
      (fun x xh ne eq => ne (A.inj xh sh (eq.trans one.symm)))
  · obtain ⟨s,z,hs,hz,sz⟩ := H12One.crossing G con high q
    exact A.seven twelve s z ((memHigh G s).mpr hs) (out z hz) sz
      (fun x xh _ eq => found ⟨x,xh,eq⟩)

/-- Any remaining counterexample has one specific high vertex of
    rank one, and every one of its actual neighbors is high. -/
theorem exceptional (G : Graph n) (con : Connected G) (high : G.highCount = 12)
    (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (bad : ¬ Goal G) :
    ∃ x, 3 ≤ G.degree x ∧ G.trianglesAt x = 1 ∧
      ∀ y, G.adj x y = true → 3 ≤ G.degree y := by
  by_contra none
  apply bad
  apply connectedRegular G con high q zero
  intro x xh one
  by_contra no
  apply none
  refine ⟨x,xh,one,?_⟩
  intro y xy
  by_contra sm
  exact no ⟨y,by omega,xy⟩

#print axioms Formal384b.H12Trim.Rigid.seven
#print axioms Formal384b.H12Trim.connectedRegular
#print axioms Formal384b.H12Trim.exceptional
end Formal384b.H12Trim
