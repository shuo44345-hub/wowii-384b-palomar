module

public import H11FrameCutDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {F : Physical G}

namespace Frame

abbrev core (F : Physical G) := insert F.s F.U
abbrev neighbors (F : Physical G) := nbr G (core F) F.s

theorem tipOff (F : Physical G) : F.tip ∉ core F := by simp [core,F.hubTip.symm,F.tipOut]
theorem mateOff (F : Physical G) : F.mate ∉ core F := by simp [core,F.distinctGuards.symm,F.mateOut]

theorem noThird (A : Frame F) (x : Fin n) (xo : x ∉ core F) (a b c : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xa : G.adj x a = true) (xb : G.adj x b = true) (xc : G.adj x c = true) : False := by
  have high := degreeAtLeastThree G x a b c ab ac bc xa xb xc
  have low := A.low x xo
  omega

theorem hubSupported (A : Frame F)
    (no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7) :
    Supported G (insert F.tip (insert F.mate (core F))) F.s := by
  intro y z sy sz yz
  by_contra out
  have yt : y ≠ F.tip := fun e => out (Finset.mem_insert.mpr (Or.inl e))
  have ym : y ≠ F.mate := fun e => out (Finset.mem_insert.mpr (Or.inr
    (Finset.mem_insert.mpr (Or.inl e))))
  have yo : y ∉ core F := fun h => out (Finset.mem_insert.mpr (Or.inr
    (Finset.mem_insert.mpr (Or.inr h))))
  have ys := (G.symm _ _).trans sy
  have zy := (G.symm _ _).trans yz
  have zo : z ∉ F.U := by
    intro zu
    exact yo (A.support z zu y F.s zy ((G.symm _ _).trans sz) ys)
  have zt : z ≠ F.tip := by
    intro eq
    subst z
    exact A.noThird F.tip (tipOff F) F.s F.mate y F.distinctGuards (edgeNe G sy)
      ym.symm F.tipHubEdge F.tipMateEdge zy
  exact no (twoTips A y z (fun h => yo (Finset.mem_insert.mpr (Or.inr h))) zo yt ym zt
    (edgeNe G sz) ys yz)

theorem paidNeighbors (F : Physical G) : neighbors F = paid F := by
  ext x
  constructor
  · intro h
    obtain ⟨xh,sx⟩ := Finset.mem_filter.mp h
    have xu := (Finset.mem_insert.mp xh).resolve_left (edgeNe G sx).symm
    exact (paidIff F x xu).mpr ((G.symm _ _).trans sx)
  · intro xp
    have xu := paidIn F xp
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr xu),
      (G.symm _ _).trans ((paidIff F _ xu).mp xp)⟩

theorem extraHub (A : Frame F)
    (no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7) :
    G.trianglesAt F.s = edgeCount G (neighbors F) + bit G F.s F.mate := by
  let J := neighbors F
  have tip : F.tip ∉ J := fun h => tipOff F (Finset.mem_filter.mp h).1
  have mate : F.mate ∉ J := fun h => mateOff F (Finset.mem_filter.mp h).1
  have off : F.tip ∉ insert F.mate J := by simp [F.mateTip.symm,tip]
  have zero (x : Fin n) (quiet : ∀ u ∈ J, G.adj x u ≠ true) : degreeOn G J x = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨zj,xz⟩ := Finset.mem_filter.mp hz
    exact quiet z zj xz
  have tip0 : degreeOn G J F.tip = 0 := by
    apply zero
    intro u uj tu
    have um : u ≠ F.mate := fun e => mate (e ▸ uj)
    have su := (Finset.mem_filter.mp uj).2
    exact A.noThird F.tip (tipOff F) F.s F.mate u F.distinctGuards (edgeNe G su)
      um.symm F.tipHubEdge F.tipMateEdge tu
  have st := (G.symm _ _).trans F.tipHubEdge
  have sh : F.s ∈ insert F.tip (insert F.mate (core F)) := by simp [core]
  rw [actualLinkEdges G _ _ sh (A.hubSupported no)]
  by_cases sm : G.adj F.s F.mate = true
  · have mate0 : degreeOn G J F.mate = 0 := by
      apply zero
      intro u uj mu
      have ut : u ≠ F.tip := fun e => tip (e ▸ uj)
      have su := (Finset.mem_filter.mp uj).2
      exact A.noThird F.mate (mateOff F) F.s F.tip u F.hubTip (edgeNe G su)
        ut.symm ((G.symm _ _).trans sm) ((G.symm _ _).trans F.tipMateEdge) mu
    have eq : nbr G (insert F.tip (insert F.mate (core F))) F.s =
        insert F.tip (insert F.mate J) := by
      simp only [J,neighbors,nbr,Finset.filter_insert,if_pos st,if_pos sm]
    rw [eq,edgeInsert G _ F.tip off,edgeInsert G _ F.mate mate,degreeAdd G _ F.mate F.tip mate,
      tip0,mate0,bitBy _ _ _ F.tipMateEdge,bitBy _ _ _ sm,Nat.add_zero,Nat.add_zero]
  · have eq : nbr G (insert F.tip (insert F.mate (core F))) F.s = insert F.tip J := by
      simp only [J,neighbors,nbr,Finset.filter_insert,if_pos st,if_neg sm]
    rw [eq,edgeInsert G _ F.tip tip,tip0,bitOff _ _ _ sm]

#print axioms hubSupported
#print axioms extraHub
end Frame
end Formal384b.H11SinglePendant
