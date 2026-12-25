module

public import H11J7QuadDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven
open H11Rank Cycle
variable {n : Nat} {G : Graph n}

theorem silent (G : Graph n) (U V : Finset (Fin n)) (sub : V ⊆ U)
    (quiet : ∀ t ∈ U, t ∉ V → ∀ z ∈ U, G.adj t z ≠ true) :
    edgeCount G U = edgeCount G V := by
  have row (x : Fin n) (hx : x ∈ U) :
      (∑ y ∈ U, oriented G x y) = ∑ y ∈ V, oriented G x y := by
    symm
    apply Finset.sum_subset sub
    intro y hy out
    have no : G.adj x y ≠ true := fun e => quiet y hy out x hx ((G.symm _ _).trans e)
    simp [oriented,no]
  unfold edgeCount
  rw [Finset.sum_congr rfl row]
  symm
  apply Finset.sum_subset sub
  intro x hx out
  apply Finset.sum_eq_zero
  intro y hy
  simp [oriented,quiet x hx out y (sub hy)]

namespace Counter
variable {B : Counter G}

theorem lowBound (B : Counter G) : B.low.card ≤ 2 := B.lowRows

theorem activeCount (B : Counter G) (S : Finset (Fin n)) (sub : S ⊆ B.M) :
    edgeCount G S = edgeCount G (S ∩ B.live) := by
  apply silent G _ _ Finset.inter_subset_left
  intro t ht out z hz tz
  exact out (Finset.mem_inter.mpr ⟨ht,Finset.mem_filter.mpr ⟨sub ht,z,sub hz,tz⟩⟩)

theorem atLeastTwo (B : Counter G) : 2 ≤ B.live.card := by
  by_contra small
  have zero (S : Finset (Fin n)) (sub : S ⊆ B.M) : edgeCount G S = 0 := by
    rw [B.activeCount S sub]
    have upper := edgeBound G (S ∩ B.live)
    have cap := Finset.card_le_card (show S ∩ B.live ⊆ B.live from Finset.inter_subset_right)
    rw [show (S ∩ B.live).card - 1 = 0 by omega,Nat.mul_zero] at upper
    omega
  exact B.edgesNe ((zero _ B.xm).trans (zero _ B.ym).symm)

theorem rankAfterTwo (B : Counter G) (two : 2 ≤ B.low.card) :
    4 ≤ G.trianglesAt B.x ∧ 4 ≤ G.trianglesAt B.y := by
  obtain ⟨a,al,b,bl,ab⟩ := Finset.one_lt_card.mp two
  obtain ⟨ar,da⟩ := Finset.mem_filter.mp al
  obtain ⟨br,db⟩ := Finset.mem_filter.mp bl
  have rank (t : Fin n) (tu : t ∈ B.F.U) (off : t ∉ B.J) : 4 ≤ G.trianglesAt t :=
    (B.twoSlots a b t (B.ju (B.rj ar)) (B.ju (B.rj br)) tu ab
      (fun e => off (e.symm ▸ B.rj ar)) (fun e => off (e.symm ▸ B.rj br))
      (by rw [B.degreeR _ ar,da]) (by rw [B.degreeR _ br,db])).1
  exact ⟨rank _ B.xu B.outX,rank _ B.yu B.outY⟩

namespace Quad
variable (Q : B.Quad)

theorem overlap (Q : B.Quad) : (B.X ∩ B.Y).card ≤ 3 := by
  by_contra large
  have xx := Finset.eq_of_subset_of_card_le
    (show B.X ∩ B.Y ⊆ B.X from Finset.inter_subset_left)
    (by have a := Finset.card_le_card B.xm; rw [Q.four] at a; omega)
  have yy := Finset.eq_of_subset_of_card_le
    (show B.X ∩ B.Y ⊆ B.Y from Finset.inter_subset_right)
    (by have a := Finset.card_le_card B.ym; rw [Q.four] at a; omega)
  exact B.listsNe (xx.symm.trans yy)

theorem bothLarge (Q : B.Quad) (x3 : 3 ≤ B.X.card) (y3 : 3 ≤ B.Y.card) : False := by
  have used := Q.charge B.live (fun _ h => ⟨h,Or.inl x3,Or.inl y3⟩)
  have small := used.trans B.lowBound
  obtain ⟨rx,ry⟩ := B.rankAfterTwo (B.atLeastTwo.trans used)
  have cap (S : Finset (Fin n)) (sub : S ⊆ B.M) : edgeCount G S ≤ 1 := by
    rw [B.activeCount _ sub]
    exact atMostOneEdge G _ ((Finset.card_le_card Finset.inter_subset_right).trans small)
  have ex := cap _ B.xm
  have ey := cap _ B.ym
  have cross := Q.overlap
  have dx := B.rankX
  have dy := B.rankY
  have ne := B.edgesNe
  by_cases adj : G.adj B.x B.y = true
  · rw [if_pos adj] at dx dy
    omega
  · rw [if_neg adj] at dx dy
    omega

theorem threeY (Q : B.Quad) (x2 : B.X.card = 2) (y3 : B.Y.card = 3) : False := by
  have size : B.M.card + (B.X ∩ B.Y).card = B.X.card + B.Y.card :=
    Finset.card_union_add_card_inter _ _
  rw [Q.four,x2,y3] at size
  have common : (B.X ∩ B.Y).card = 1 := by omega
  have rx := B.rankX
  have ry := B.rankY
  rw [if_pos (B.smallX x2).1,common] at rx ry
  have ne := B.diff _ _ B.xu B.yu B.xy
  have lx := B.floor _ B.xu
  have ly := B.floor _ B.yu
  have cap := atMostOneEdge G B.X x2.le
  have dense : 2 ≤ edgeCount G B.Y := by omega
  have available (v : Fin n) (hv : v ∈ B.M \ B.X) : B.allows v := by
    obtain ⟨vm,no⟩ := Finset.mem_sdiff.mp hv
    have vy := (Finset.mem_union.mp vm).resolve_left no
    refine ⟨Finset.mem_filter.mpr ⟨vm,?_⟩,Or.inr no,Or.inl y3.ge⟩
    by_contra isolated
    have upper := isolatedBound G B.Y v vy
      (fun w wy vw => isolated ⟨w,B.ym wy,vw⟩) y3.le
    omega
  have charge := Q.charge _ available
  rw [Finset.card_sdiff_of_subset B.xm,Q.four,x2] at charge
  have tiny : B.low.card ≤ 1 := B.oneLow x2
  omega

#print axioms bothLarge
#print axioms threeY
end Quad
end Counter
end Formal384b.H11SinglePendant.Seven
