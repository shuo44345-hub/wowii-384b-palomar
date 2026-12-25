module

public import HAnchorSeedDec12
public import HAnchorGuardDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11SinglePendant H11Strict
variable {n : Nat}

/-- Two distinct degree-two vertices in a matching core suffice.
Both color classes, with their opposite tips, are actually omittable. -/
theorem twoTips (G : Graph n) (C : EarMatching.Core G) (t v : Fin n)
    (dt : G.degree t = 2) (dv : G.degree v = 2) (ne : t ≠ v) :
    gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  have T := padOne G t dt
  have V := padOne G v dv
  by_cases cross : ∃ i ∈ contacts G t, ∃ j ∈ contacts G v, G.adj i j = true
  · obtain ⟨i,hi,j,hj,ij⟩ := cross
    obtain ⟨_,_,R⟩ := crossed C dt dv ne hi hj ij
    obtain ⟨_,_,F⟩ := R.optimize
    exact F.enough C T V (by simp)
  · obtain ⟨_,_,R⟩ := together C dt dv cross
    obtain ⟨_,_,F⟩ := R.optimize
    have size : (({t} : Nodes n) ∪ {v}).card = 2 := by simp [ne]
    exact F.enough C (T.join V) (padEmpty G) (by rw [size]; simp)

/-- The only remaining core has precisely one nonisolated low triangle. -/
theorem reduceOne (G : Graph n) (C : EarMatching.Core G)
    (one : ∀ t, G.degree t = 2 → (∀ v, G.degree v = 2 → v = t) →
      gammaTwo G ≤ n - (triangleValueCount G+1)/2) :
    gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  obtain ⟨t,dt⟩ := C.has
  by_contra no
  apply no
  apply one t dt
  intro v dv
  by_contra ne
  exact no (twoTips G C v t dv dt ne)

#print axioms twoTips
#print axioms reduceOne
end Formal384b.Anchored
