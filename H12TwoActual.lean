module

public import H12TwoOriginal
public import H12ZeroStructure
public import H12BareLowDec12

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn)
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H12ZeroStructure (positiveRanks supported)
variable {n : Nat}

def internalSupport (G : Graph n) : Prop :=
  ∀ u, 3 ≤ G.degree u → ∀ v, 3 ≤ G.degree v → G.adj u v = true →
    ∃ w, 3 ≤ G.degree w ∧ G.adj u w = true ∧ G.adj v w = true

theorem realDegree (G : Graph n) (s : Fin n)
    (only : ∀ x, 3 ≤ G.degree x → ∀ y, G.degree y ≤ 2 → G.adj x y = true → x = s)
    (x : Fin n) (hx : x ∈ (actualHigh G).erase s) :
    degreeOn G (actualHigh G) x = G.degree x := by
  obtain ⟨ne,high⟩ := Finset.mem_erase.mp hx
  apply H12Bare.internal_degree
  intro y e
  rw [memHigh]
  by_contra low
  exact ne (only x ((memHigh G x).mp high) y (by omega) e)

def physicalHigh (G : Graph n) (s : Fin n) (high : G.highCount = 12)
    (hs : 3 ≤ G.degree s) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : ∀ x, 3 ≤ G.degree x → ∀ y, G.degree y ≤ 2 → G.adj x y = true → x = s)
    (edge : internalSupport G) : Physical G where
  H := actualHigh G
  s := s
  hs := (memHigh G s).mpr hs
  twelve := (actualHighCard G).trans high
  floor := by
    intro v hv
    rw [realDegree G s only v hv]
    exact (memHigh G v).mp (Finset.mem_erase.mp hv).2
  inj := (positiveRanks G (actualHigh G) (by rw [actualHighCard,high]; exact q)
    (fun v hv => zero v (by rw [memHigh] at hv; omega))).1
  sup := fun x _ => supported G (actualHigh G)
    (fun v hv => zero v (by rw [memHigh] at hv; omega)) x
  edge := by
    intro u hu v hv uv
    obtain ⟨w,hw,a,b⟩ := edge u ((memHigh G u).mp hu) v ((memHigh G v).mp hv) uv
    exact ⟨w,(memHigh G w).mpr hw,a,b⟩

/-- Real high count, original degree-three neighbors, and original
    triangle count. Every internal high edge is explicitly supported. -/
theorem actualHighTwelve (G : Graph n) (s x y : Fin n)
    (high : G.highCount = 12) (hs : 3 ≤ G.degree s) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : ∀ a, 3 ≤ G.degree a → ∀ b, G.degree b ≤ 2 → G.adj a b = true → a = s)
    (edge : internalSupport G)
    (ne : x ≠ y) (sx : G.adj s x = true) (sy : G.adj s y = true)
    (cx : G.degree x = 3) (cy : G.degree y = 3) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  let A := physicalHigh G s high hs q zero only edge
  have xh : x ∈ (actualHigh G).erase s :=
    Finset.mem_erase.mpr ⟨Ne.symm (edgeNe G sx),(memHigh G _).mpr cx.ge⟩
  have yh : y ∈ (actualHigh G).erase s :=
    Finset.mem_erase.mpr ⟨Ne.symm (edgeNe G sy),(memHigh G _).mpr cy.ge⟩
  obtain ⟨O,om,size,bound⟩ := A.sevenOfTwo x y xh yh ne sx sy
    ((realDegree G s only x xh).trans cx) ((realDegree G s only y yh).trans cy)
  have cap := H12Bare.count_le G (actualHigh G)
    (fun v hv => zero v (by rw [memHigh] at hv; omega))
  rw [actualHighCard,high] at cap
  have comp := cardinal_complement O
  exact ⟨⟨complement O,(omittable_complement_iff G O).mp om,by omega⟩,by omega⟩

#print axioms Formal384b.H12Two.physicalHigh
#print axioms Formal384b.H12Two.actualHighTwelve
end Formal384b.H12Two
