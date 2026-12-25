module

public import H11TriangleSumDec12
public import H11BlindFiveDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank Cycle
variable {n : Nat} {G : Graph n}

namespace LoneTipPair
variable (P : LoneTipPair G)

theorem tipLow : P.tip ∉ actualHigh G := by
  rw [memHigh,P.dTip]
  decide

theorem mateLow : P.mate ∉ actualHigh G := by
  rw [memHigh,P.dMate]
  decide

theorem hubSupport : Supported G (insert P.tip (insert P.mate (actualHigh G))) P.hub := by
  intro y z hy hz yz
  have low : 2 ≤ G.degree y := by
    have count : ({P.hub,z} : Finset (Fin n)).card = 2 := by simp [edgeNe G hz]
    rw [← count]
    apply degreeLower
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (G.symm _ _).trans hy
    · exact yz
  by_cases high : 3 ≤ G.degree y
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr ((memHigh G _).mpr high))))
  rcases P.onlyTwo y (by omega) with h | h
  · exact Finset.mem_insert.mpr (Or.inl h)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h)))

theorem tipNo (u : Fin n) (hu : u ∈ nbr G (actualHigh G) P.hub) :
    G.adj P.tip u ≠ true ∧ G.adj P.mate u ≠ true := by
  obtain ⟨uh,hub⟩ := Finset.mem_filter.mp hu
  have um : u ≠ P.mate := fun e => P.mateLow (e ▸ uh)
  have ut : u ≠ P.tip := fun e => P.tipLow (e ▸ uh)
  constructor
  · intro tu
    have d := degreeAtLeastThree G P.tip u P.hub P.mate (edgeNe G hub).symm um
      (edgeNe G P.edgeMateHub).symm tu P.edgeHub P.edgeMate
    rw [P.dTip] at d
    omega
  · intro mu
    have d := degreeAtLeastThree G P.mate u P.hub P.tip (edgeNe G hub).symm ut
      (edgeNe G P.edgeHub).symm mu P.edgeMateHub ((G.symm _ _).trans P.edgeMate)
    rw [P.dMate] at d
    omega

theorem hubRank : G.trianglesAt P.hub = edgeCount G (nbr G (actualHigh G) P.hub) + 1 := by
  let J := nbr G (actualHigh G) P.hub
  have hh : P.hub ∈ actualHigh G := (memHigh G _).mpr P.high
  have tj : P.tip ∉ J := fun h => P.tipLow (Finset.mem_filter.mp h).1
  have mj : P.mate ∉ J := fun h => P.mateLow (Finset.mem_filter.mp h).1
  have toff : P.tip ∉ insert P.mate J := by simp [edgeNe G P.edgeMate,tj]
  have zero (x : Fin n) (off : ∀ u ∈ J, G.adj x u ≠ true) : degreeOn G J x = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨uj,xu⟩ := Finset.mem_filter.mp hu
    exact off u uj xu
  have ht := (G.symm _ _).trans P.edgeHub
  have hm := (G.symm _ _).trans P.edgeMateHub
  have eq : nbr G (insert P.tip (insert P.mate (actualHigh G))) P.hub =
      insert P.tip (insert P.mate J) := by
    simp only [J,nbr,Finset.filter_insert,if_pos ht,if_pos hm]
  rw [actualLinkEdges G (insert P.tip (insert P.mate (actualHigh G))) P.hub (by simp [hh]) P.hubSupport,eq,
      edgeInsert G _ P.tip toff,edgeInsert G J P.mate mj,degreeAdd G J P.mate P.tip mj,
      bitBy _ _ _ P.edgeMate,zero P.tip (fun u h => (P.tipNo u h).1),
      zero P.mate (fun u h => (P.tipNo u h).2),Nat.add_zero,Nat.add_zero]

theorem hubNeighbors (h : G.highCount = 11) :
    nbr G (actualHigh G) P.hub = paid (physicalOfLone P h) := by
  let F := physicalOfLone P h
  ext u
  constructor
  · intro hu
    obtain ⟨uh,edge⟩ := Finset.mem_filter.mp hu
    have ui : u ∈ F.U := Finset.mem_erase.mpr ⟨(edgeNe G edge).symm,uh⟩
    exact (paidIff F u ui).mpr ((G.symm _ _).trans edge)
  · intro hu
    have ui : u ∈ F.U := paidIn F hu
    have edge : G.adj u P.hub = true := (paidIff F u ui).mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ui).2,(G.symm _ _).trans edge⟩

theorem hubBound (h : G.highCount = 11) (few : (paid (physicalOfLone P h)).card ≤ 4) :
    G.trianglesAt P.hub ≤ 7 := by
  rw [P.hubRank,P.hubNeighbors h]
  have upper := edgeBound G (paid (physicalOfLone P h))
  have prod := Nat.mul_le_mul few (show (paid (physicalOfLone P h)).card - 1 ≤ 3 by omega)
  omega

theorem highCorrection (P : LoneTipPair G) :
    (∑ x ∈ actualHigh G, G.trianglesAt x) =
      (∑ x ∈ actualHigh G, edgeCount G (nbr G (actualHigh G) x)) + 1 := by
  let H := actualHigh G
  have hh : P.hub ∈ H := (memHigh G _).mpr P.high
  have erase : insert P.hub (H.erase P.hub) = H := Finset.insert_erase hh
  have eq : (∑ x ∈ H.erase P.hub, G.trianglesAt x) =
      ∑ x ∈ H.erase P.hub, edgeCount G (nbr G H x) := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨off,xh⟩ := Finset.mem_erase.mp hx
    exact actualLinkEdges G H x xh (supportedOfLone P x ((memHigh G _).mp xh) off)
  have left : (∑ x ∈ H, G.trianglesAt x) =
      G.trianglesAt P.hub + ∑ x ∈ H.erase P.hub, G.trianglesAt x := by
    have val := Finset.sum_insert (s := H.erase P.hub) (a := P.hub)
      (f := G.trianglesAt) (Finset.notMem_erase _ _)
    rw [erase] at val
    exact val
  have right : (∑ x ∈ H, edgeCount G (nbr G H x)) =
      edgeCount G (nbr G H P.hub) + ∑ x ∈ H.erase P.hub, edgeCount G (nbr G H x) := by
    have val := Finset.sum_insert (s := H.erase P.hub) (a := P.hub)
      (f := fun x => edgeCount G (nbr G H x)) (Finset.notMem_erase _ _)
    rw [erase] at val
    exact val
  change (∑ x ∈ H, G.trianglesAt x) = (∑ x ∈ H, edgeCount G (nbr G H x)) + 1
  have hub : G.trianglesAt P.hub = edgeCount G (nbr G H P.hub) + 1 := P.hubRank
  rw [left,right,eq,hub]
  omega

theorem highCongruence (P : LoneTipPair G) :
    ∃ t : Nat, (∑ x ∈ actualHigh G, G.trianglesAt x) = 3*t + 1 := by
  obtain ⟨t,ht⟩ := triangleHandshake G (actualHigh G)
  exact ⟨t,by rw [P.highCorrection,ht]⟩

#print axioms hubRank
#print axioms hubBound
#print axioms highCongruence
end LoneTipPair
end Formal384b.H11SinglePendant
