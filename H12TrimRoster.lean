module

public import H12TrimConnected
public import H12OneContact

@[expose] public section

namespace Formal384b.H12Trim
open H11SinglePendant (actualHigh actualHighCard memHigh degreeAtLeastThree)
open H11Rank (degreeOn degreeProduct twiceEdges actualLinkEdges edgeCount)
open H12Two (neigh sizeNeigh)
variable {n : Nat} {G : Graph n} {H : Finset (Fin n)}

theorem Rigid.minTwo (A : Rigid G H) (x : Fin n) (hx : x ∈ H) :
    2 ≤ degreeOn G H x := by
  have bound := degreeProduct G H x hx (A.sup _ hx)
  have pos := A.pos x hx
  by_contra small
  rw [show degreeOn G H x - 1 = 0 by omega,Nat.mul_zero] at bound
  omega

theorem Rigid.minThree (A : Rigid G H) (x : Fin n) (hx : x ∈ H)
    (large : G.trianglesAt x ≠ 1) : 3 ≤ degreeOn G H x := by
  have bound := degreeProduct G H x hx (A.sup _ hx)
  have pos := A.pos x hx
  have low := A.minTwo x hx
  by_contra small
  rw [show degreeOn G H x = 2 by omega] at bound
  omega

theorem Rigid.atOne (A : Rigid G H) (x : Fin n) (hx : x ∈ H)
    (one : G.trianglesAt x = 1) : degreeOn (restrict G H) H x = 2 := by
  let T := restrict G H
  let N := neigh T x H
  have paid : ∀ y ∈ N, 1 ≤ degreeOn T N y := by
    intro y hy
    obtain ⟨yh,xy⟩ := Finset.mem_filter.mp hy
    obtain ⟨w,wh,xw,yw⟩ := supportedEdges G H x hx y yh xy
    exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨wh,xw⟩,yw⟩⟩
  have sum := Finset.sum_le_sum paid
  have eq : (∑ _ ∈ N, 1) = degreeOn T H x := by simp [N,sizeNeigh]
  have links : T.trianglesAt x = edgeCount T N :=
    actualLinkEdges T H x hx (A.restrictTo.sup x hx)
  have val : T.trianglesAt x = 1 := (rank G H A.sup x).trans one
  rw [eq,twiceEdges,← links,val] at sum
  exact le_antisymm sum (A.restrictTo.minTwo x hx)

/-- No internal triangle-support hypothesis here. All original
    low contacts are retained, including possible low-low edges. -/
structure Input (G : Graph n) where
  s : Fin n
  z : Fin n
  high : G.highCount = 12
  hs : 3 ≤ G.degree s
  hz : G.degree z ≤ 2
  sz : G.adj s z = true
  q : 13 ≤ triangleValueCount G
  zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0
  only : ∀ x, 3 ≤ G.degree x → ∀ y, G.degree y ≤ 2 → G.adj x y = true → x = s

namespace Input
abbrev origH (_ : Input G) := actualHigh G
abbrev T (I : Input G) := restrict G I.origH

theorem twelve (I : Input G) : I.origH.card = 12 := (actualHighCard G).trans I.high
theorem sm (I : Input G) : I.s ∈ I.origH := (memHigh G _).mpr I.hs
theorem low (I : Input G) (x) (hx : x ∉ I.origH) : G.degree x ≤ 2 := by
  change x ∉ actualHigh G at hx
  rw [memHigh] at hx
  omega

theorem out (I : Input G) : I.z ∉ I.origH := by
  intro h
  have hi := (memHigh G I.z).mp h
  have lo := I.hz
  omega

theorem rigid (I : Input G) : Rigid G I.origH :=
  rigidOfZero G I.origH I.twelve I.q (fun v hv => I.zero v (I.low v hv))

theorem rankEq (I : Input G) (v) : I.T.trianglesAt v = G.trianglesAt v :=
  rank G I.origH I.rigid.sup v

theorem szNew (I : Input G) : I.T.adj I.s I.z = true :=
  (external G I.origH I.out I.s).trans I.sz

theorem hub (I : Input G) : I.s ∈ actualHigh I.T := by
  have count : 1 < (neigh I.T I.s I.origH).card := I.rigid.restrictTo.minTwo I.s I.sm
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp count
  obtain ⟨ah,sa⟩ := Finset.mem_filter.mp ha
  obtain ⟨bh,sb⟩ := Finset.mem_filter.mp hb
  exact (memHigh I.T _).mpr (degreeAtLeastThree I.T I.s a b I.z ab
    (fun e => I.out (e ▸ ah)) (fun e => I.out (e ▸ bh)) sa sb I.szNew)

theorem highSub (I : Input G) : actualHigh I.T ⊆ I.origH := by
  intro x hx
  by_contra off
  have hi := (memHigh I.T x).mp hx
  have same : I.T.degree x = G.degree x := lowDegree G I.origH off
  have lo := I.low x off
  omega

theorem row (I : Input G) (x : Fin n) (xh : x ∈ I.origH) (xs : x ≠ I.s)
    (y : Fin n) (e : I.T.adj x y = true) : y ∈ I.origH := by
  by_contra off
  exact xs (I.only x ((memHigh G _).mp xh) y (I.low y off) (original G I.origH e))

theorem internal (I : Input G) (x : Fin n) (xh : x ∈ I.origH) (xs : x ≠ I.s) :
    degreeOn I.T I.origH x = I.T.degree x := H12Bare.internal_degree _ _ _ (I.row x xh xs)

theorem roster (I : Input G) (x : Fin n) :
    x ∈ actualHigh I.T ↔ x ∈ I.origH ∧ (x = I.s ∨ G.trianglesAt x ≠ 1) := by
  constructor
  · intro h
    have xh := I.highSub h
    refine ⟨xh,?_⟩
    by_cases xs : x = I.s
    · exact Or.inl xs
    right
    intro one
    have two : I.T.degree x = 2 := (I.internal x xh xs).symm.trans (I.rigid.atOne x xh one)
    have hi := (memHigh I.T x).mp h
    omega
  · rintro ⟨xh,xs | xr⟩
    · subst x; exact I.hub
    by_cases xs : x = I.s
    · subst x; exact I.hub
    exact (memHigh I.T _).mpr ((I.rigid.restrictTo.minThree x xh
      (fun e => xr ((I.rankEq x).symm.trans e))).trans (I.internal x xh xs).le)

#print axioms Formal384b.H12Trim.Rigid.atOne
#print axioms Formal384b.H12Trim.Input.hub
#print axioms Formal384b.H12Trim.Input.roster
end Input
end Formal384b.H12Trim
