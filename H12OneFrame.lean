module

public import H12TwoBase
public import H12PathColor

@[expose] public section

namespace Formal384b.H12One
open H11Rank (degreeOn)
variable {n : Nat} {G : Graph n}

/-- The eleven-point form needs only local information at vertices
    with independent neighborhoods in the doubly deleted graph. -/
structure Frame (G : Graph n) where
  K : Finset (Fin n)
  e : Fin n
  a : Fin n
  b : Fin n
  size : K.card = 11
  mem : e ∈ K
  left : a ∈ K.erase e
  right : b ∈ K.erase e
  ne : a ≠ b
  ea : G.adj e a = true
  eb : G.adj e b = true
  floor : ∀ x ∈ K.erase e, 3 ≤ degreeOn G K x
  off : ∀ x ∈ K.erase e, x ≠ a → x ≠ b → 3 ≤ degreeOn G (K.erase e) x
  inj : Set.InjOn G.trianglesAt (↑(K.erase e) : Set (Fin n))
  count : ∀ x ∈ K.erase e, x ≠ a → x ≠ b →
    (∀ y ∈ K.erase e, G.adj x y = true →
      ∀ z ∈ K.erase e, G.adj x z = true → G.adj y z ≠ true) →
    G.trianglesAt x = degreeOn G (K.erase e) x

abbrev Frame.J (F : Frame G) := F.K.erase F.e

def Frame.Target (F : Frame G) : Prop :=
  ∃ D : Finset (Fin n), D ⊆ F.K ∧ D.card ≤ 5 ∧ (F.a ∈ D ∨ F.e ∈ D) ∧
    ∀ u ∈ F.K, u ∉ D → 2 ≤ degreeOn G D u

end Formal384b.H12One
