module

public import H11SixRingDec12

@[expose] public section

/-! The exceptional six-ring rows are represented on the original graph.
Changing the origin and direction of the six rim labels never changes
the graph, its ranks, or the physical vertices retained in an argument. -/
namespace Formal384b.H11SinglePendant.Cycle
open H11Rank
variable {n : Nat} {G : Graph n}
abbrev I := Fin 6
abbrev Mask := Finset I

def turn (a : I) (rev : Bool) (i : I) : I :=
  ⟨(if rev then a.val + 6 - i.val else a.val + i.val) % 6, Nat.mod_lt _ (by decide)⟩

theorem turnOrigin : ∀ a : I, ∀ b : Bool, turn a b 0 = a := by decide

theorem turnInj : ∀ a : I, ∀ b : Bool, ∀ i j : I,
    turn a b i = turn a b j → i = j := by decide +kernel

theorem turnEdge : ∀ a : I, ∀ b : Bool, ∀ i j : I,
    cyclic6 i j → cyclic6 (turn a b i) (turn a b j) := by decide +kernel

theorem turnOther : ∀ a t : I, a ≠ t → ∃ b : Bool,
    turn a b 1 = t ∨ turn a b 2 = t ∨ turn a b 3 = t := by decide +kernel

def sideMask (k : Nat) : Mask := Finset.univ.filter (fun i : I => i.val % 2 = k)

theorem sideCard : ∀ k : Fin 2, (sideMask k.val).card = 3 := by decide +kernel

theorem oppositeRule : ∀ k l : Fin 2, k.val + l.val = 1 → ∀ i : I, i ∉ sideMask k.val →
    ∃ j t : I, j ∈ sideMask k.val ∧ t ∈ sideMask k.val ∧ j ≠ t ∧ cyclic6 i j ∧ cyclic6 i t :=
  by decide +kernel

structure Obstacle (G : Graph n) where
  F : Physical G
  A : Frame F
  f : Fin n
  fu : f ∈ F.U
  D : SixRing F f
  R : D.Residual
  no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7

namespace Obstacle
variable (B : Obstacle G)

abbrev x := B.R.x
abbrev y := B.R.y
abbrev w := B.R.w
abbrev s := B.F.s
abbrev v := B.D.point
abbrev H := insert B.s B.F.U

def flip : Obstacle G where
  F := B.F
  A := B.A
  f := B.f
  fu := B.fu
  D := B.D
  no := B.no
  R := ⟨B.w,B.y,B.x,B.R.wu,B.R.yu,B.R.xu,B.R.wf,B.R.yf,B.R.xf,B.R.ynf,B.R.xnf,
    B.R.xy.symm,B.R.off,B.R.ws,B.R.ys,B.R.xs,B.R.cubic,by
      intro u hu
      rcases B.R.cover u hu with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

def relabel (a : I) (rev : Bool) : SixRing B.F B.f where
  point i := B.v (turn a rev i)
  inj := fun i j e => turnInj a rev i j (B.D.inj e)
  inside i := B.D.inside (turn a rev i)
  spoke i := B.D.spoke (turn a rev i)
  edge i j e := B.D.edge _ _ (turnEdge a rev i j e)

theorem sameRim (a : I) (rev : Bool) : (B.relabel a rev).rim = B.D.rim := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨turn a rev i,Finset.mem_univ _,rfl⟩
  · rw [B.D.six,(B.relabel a rev).six]

def move (a : I) (rev : Bool) : Obstacle G where
  F := B.F
  A := B.A
  f := B.f
  fu := B.fu
  D := B.relabel a rev
  no := B.no
  R := ⟨B.w,B.x,B.y,B.R.wu,B.R.xu,B.R.yu,B.R.wf,B.R.xf,B.R.yf,B.R.xnf,B.R.ynf,
    B.R.xy,by rw [B.sameRim]; exact B.R.off,B.R.ws,B.R.xs,B.R.ys,B.R.cubic,by
      rw [B.sameRim]
      exact B.R.cover⟩

def mask (z : Fin n) : Mask := Finset.univ.filter (fun i => G.adj z (B.v i) = true)
def spots (M : Mask) := M.image B.v

theorem memMask (z : Fin n) (i : I) : i ∈ B.mask z ↔ G.adj z (B.v i) = true := by
  simp [mask]

theorem memSpots (i : I) (M : Mask) : B.v i ∈ B.spots M ↔ i ∈ M := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    exact B.D.inj e ▸ hj
  · exact fun h => Finset.mem_image.mpr ⟨i,h,rfl⟩

theorem spotSize (M : Mask) : (B.spots M).card = M.card :=
  Finset.card_image_of_injective _ B.D.inj

theorem spotIn (M : Mask) : B.spots M ⊆ B.F.U := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact B.D.inside i

theorem spotRim (M : Mask) : B.spots M ⊆ B.D.rim := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem maskEdges (z : Fin n) (t : Fin n) :
    t ∈ B.spots (B.mask z) ↔ t ∈ B.D.rim ∧ G.adj z t = true := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,(B.memMask z i).mp hi⟩
  · rintro ⟨h,e⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i,(B.memMask z i).mpr e,rfl⟩

theorem degreeSpots (z : Fin n) (M : Mask) :
    degreeOn G (B.spots M) z = (B.mask z ∩ M).card := by
  have eq : nbr G (B.spots M) z = B.spots (B.mask z ∩ M) := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,e⟩ := Finset.mem_filter.mp h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact (B.memSpots i _).mpr (Finset.mem_inter.mpr ⟨(B.memMask z i).mpr e,hi⟩)
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_filter.mpr ⟨(B.memSpots _ _).mpr h2,(B.memMask _ _).mp h1⟩
  change (nbr G (B.spots M) z).card = _
  rw [eq,B.spotSize]

theorem notRimX : B.x ∉ B.D.rim := by
  intro h
  exact B.R.xf ((G.symm _ _).trans (Finset.mem_filter.mp (B.D.spokes h)).2)

theorem notRimY : B.y ∉ B.D.rim := B.flip.notRimX

theorem vf (i : I) : B.v i ≠ B.f := (edgeNe G (B.D.spoke i)).symm

theorem vw (i : I) : B.v i ≠ B.w := by
  intro h
  exact B.R.off (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)

theorem vx (i : I) : B.v i ≠ B.x := by
  intro h
  exact B.notRimX (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)

theorem vy (i : I) : B.v i ≠ B.y := B.flip.vx i

theorem xw : B.x ≠ B.w := by
  intro h
  apply B.R.xf
  change G.adj B.x B.f = true
  rw [h]
  exact (G.symm B.w B.f).trans B.R.wf

theorem yw : B.y ≠ B.w := B.flip.xw

theorem rankFloor (t : Fin n) (tu : t ∈ B.F.U) : 2 ≤ G.trianglesAt t :=
  (rankFacts B.A).2.1 t tu

theorem ranksDiffer (x y : Fin n) (xu : x ∈ B.F.U) (yu : y ∈ B.F.U) (ne : x ≠ y) :
    G.trianglesAt x ≠ G.trianglesAt y := fun e => ne ((rankFacts B.A).1 xu yu e)

theorem rankIs (t : Fin n) (tu : t ∈ B.F.U) :
    G.trianglesAt t = edgeCount G (nbr G B.H t) :=
  actualLinkEdges G _ t (Finset.mem_insert.mpr (Or.inr tu)) (B.A.support t tu)

theorem threeRows (x y z : Fin n) (xu : x ∈ B.F.U) (yu : y ∈ B.F.U) (zu : z ∈ B.F.U)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    10 ≤ degreeOn G B.H x + degreeOn G B.H y + degreeOn G B.H z := by
  have dx : 3 ≤ degreeOn G B.H x := internalFloor B.A x xu
  have dy : 3 ≤ degreeOn G B.H y := internalFloor B.A y yu
  have dz : 3 ≤ degreeOn G B.H z := internalFloor B.A z zu
  by_contra no
  have cap (t : Fin n) (tu : t ∈ B.F.U) (three : degreeOn G B.H t = 3) :
      G.trianglesAt t ≤ 3 := by
    have p := (rankFacts B.A).2.2 t tu
    change 2 * G.trianglesAt t ≤ degreeOn G B.H t * (degreeOn G B.H t - 1) at p
    rw [three] at p
    omega
  have l1 := B.rankFloor x xu
  have l2 := B.rankFloor y yu
  have l3 := B.rankFloor z zu
  have u1 := cap x xu (by omega)
  have u2 := cap y yu (by omega)
  have u3 := cap z zu (by omega)
  have d1 := B.ranksDiffer x y xu yu xy
  have d2 := B.ranksDiffer x z xu zu xz
  have d3 := B.ranksDiffer y z yu zu yz
  omega

#print axioms sameRim
#print axioms threeRows
end Obstacle
end Formal384b.H11SinglePendant.Cycle
