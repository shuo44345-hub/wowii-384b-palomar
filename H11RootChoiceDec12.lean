module

public import H11ReserveDec12

@[expose] public section

namespace Formal384b.H11Reserve
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n}

/-- No triangle has one low vertex and two high vertices. -/
def NoOrdinary (G : Graph n) : Prop :=
  ∀ x a b, 3 ≤ G.degree x → G.degree a = 2 →
    G.adj x a = true → G.adj x b = true → G.adj a b = true → G.degree b ≤ 2

def TouchLow (G : Graph n) (x : Fin n) : Prop :=
  ∃ a b, G.degree a = 2 ∧ G.adj x a = true ∧ G.adj x b = true ∧ G.adj a b = true

noncomputable def roots (G : Graph n) : Finset (Fin n) := by
  classical
  exact (actualHigh G).filter (TouchLow G)

theorem inRoots (G : Graph n) (x : Fin n) :
    x ∈ roots G ↔ 3 ≤ G.degree x ∧ TouchLow G x := by
  classical
  simp only [roots,Finset.mem_filter,memHigh]

theorem rootIn (G : Graph n) : roots G ⊆ actualHigh G :=
  fun x hx => (memHigh G x).mpr ((inRoots G x).mp hx).1

theorem triangleDegree (G : Graph n) (x a b : Fin n)
    (xa : G.adj x a = true) (xb : G.adj x b = true) (ab : G.adj a b = true) :
    2 ≤ G.degree a := by
  have pair : ({x,b} : Finset (Fin n)).card = 2 := by simp [edgeNe G xb]
  rw [← pair]
  apply degreeLower
  intro y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact (G.symm _ _).trans xa
  · exact ab

theorem supportAway (G : Graph n) (x : Fin n) (hx : x ∈ actualHigh G \ roots G) :
    Supported G (actualHigh G) x := by
  obtain ⟨xh,out⟩ := Finset.mem_sdiff.mp hx
  intro a b xa xb ab
  apply (memHigh G a).mpr
  by_contra low
  have d := triangleDegree G x a b xa xb ab
  exact out ((inRoots G x).mpr ⟨(memHigh G x).mp xh,a,b,by omega,xa,xb,ab⟩)

structure LowPair (G : Graph n) (x a b : Fin n) : Prop where
  high : 3 ≤ G.degree x
  lo : G.degree a ≤ 2
  low : G.degree b ≤ 2
  xa : G.adj x a = true
  xb : G.adj x b = true
  ab : G.adj a b = true

theorem rootPair (none : NoOrdinary G) (x : Fin n) (hx : x ∈ roots G) :
    ∃ a b, LowPair G x a b := by
  obtain ⟨high,a,b,d,xa,xb,ab⟩ := (inRoots _ _).mp hx
  exact ⟨a,b,high,d.le,none x a b high d xa xb ab,xa,xb,ab⟩

namespace LowPair
variable {x a b : Fin n} (P : LowPair G x a b)

theorem swap (P : LowPair G x a b) : LowPair G x b a :=
  ⟨P.high,P.low,P.lo,P.xb,P.xa,(G.symm _ _).trans P.ab⟩

theorem unique (P : LowPair G x a b) (y : Fin n) (high : 3 ≤ G.degree y)
    (ya : G.adj y a = true) : y = x := by
  by_contra ne
  have yb : y ≠ b := by
    intro e
    rw [e] at high
    have low := P.low
    omega
  have d := degreeAtLeastThree G a y x b ne yb (edgeNe G P.xb)
    ((G.symm _ _).trans ya) ((G.symm _ _).trans P.xa) P.ab
  have low := P.lo
  omega

end LowPair

theorem severalRoots (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (none : NoOrdinary G) (many : 2 ≤ (roots G).card) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7 ∧ gammaTwo G ≤ n-7 := by
  classical
  let a : Fin n → Fin n := fun x => if hx : x ∈ roots G then (rootPair none x hx).choose else x
  have vertex (x : Fin n) (hx : x ∈ roots G) : ∃ b, LowPair G x (a x) b := by
    simp only [a,dif_pos hx]
    exact (rootPair none x hx).choose_spec
  have inj : Set.InjOn a (↑(roots G) : Set (Fin n)) := by
    intro x hx y hy eq
    obtain ⟨b,P⟩ := vertex x hx
    obtain ⟨c,Q⟩ := vertex y hy
    exact Q.unique x P.high (by rw [← eq]; exact P.xa)
  let L := (roots G).image a
  have apart : Disjoint L (actualHigh G) := by
    apply Finset.disjoint_left.mpr
    intro t ht th
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,P⟩ := vertex x hx
    have lo := P.lo
    have hi := (memHigh G _).mp th
    omega
  have cost : (roots G).card + 2 ≤ 2 * L.card := by
    unfold L
    rw [Finset.card_image_of_injOn inj]
    omega
  refine actualReserve G q h (roots G) L (rootIn G) apart (supportAway G) ?_ cost
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨b,P⟩ := vertex x hx
  have keepX : x ∉ L ∪ (actualHigh G \ roots G) := by
    intro h
    rcases Finset.mem_union.mp h with xl | xw
    · exact Finset.disjoint_left.mp apart xl (rootIn G hx)
    · exact (Finset.mem_sdiff.mp xw).2 hx
  have keepB : b ∉ L ∪ (actualHigh G \ roots G) := by
    intro h
    rcases Finset.mem_union.mp h with bl | bw
    · obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp bl
      obtain ⟨c,Q⟩ := vertex y hy
      have yx := P.swap.unique y Q.high (by rw [← eq]; exact Q.xa)
      subst y
      exact edgeNe G P.ab eq
    · have hi := (memHigh G _).mp (Finset.mem_sdiff.mp bw).1
      have lo := P.low
      omega
  exact ⟨x,b,edgeNe G P.xb,(G.symm _ _).trans P.xa,P.ab,keepX,keepB⟩

#print axioms supportAway
#print axioms severalRoots
end Formal384b.H11Reserve
