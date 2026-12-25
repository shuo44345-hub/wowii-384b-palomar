module

public import HAnchorTwinPressureDec12
public import HAnchorTwinCheapDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BlueDuo
variable (F : BlueDuo S a c u v)

include F

theorem highDegree {i} (ib : i ∈ B) (ia : i ≠ a) (ic : i ≠ c) : 4 ≤ G.degree i := by
  have floor := F.otherLow (S.bHigh ib) ia ic
  have rank := G.two_mul_trianglesAt_le_degree_product i
  by_contra low
  have bound := Nat.mul_le_mul (show G.degree i ≤ 3 by omega) (show G.degree i - 1 ≤ 2 by omega)
  omega

theorem pressureLeft (free : Disjoint F.left.R ({p,q} : Nodes n))
    (thick : ∀ x ∈ F.left.R, 2 ≤ degreeOn G A x) :
    ∃ i ∈ S.X, degreeOn G A i < 2 + degreeOn G F.left.R i := by
  apply F.left.pressure (fun h => by obtain ⟨_,hit⟩ := h; exact F.noIntruder hit) free _ thick
  intro i ib ia hit
  apply F.highDegree ib ia
  intro eq
  subst i
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hit
  obtain ⟨xl,cx⟩ := Finset.mem_filter.mp hx
  exact Finset.disjoint_left.mp F.dis xl (Finset.mem_filter.mpr ⟨F.left.ra xl,cx⟩)

theorem pressureRight (quiet : ¬ ∃ w, F.right.Intruder w)
    (free : Disjoint F.right.R ({p,q} : Nodes n))
    (thick : ∀ x ∈ F.right.R, 2 ≤ degreeOn G A x) :
    ∃ i ∈ S.X, degreeOn G A i < 2 + degreeOn G F.right.R i := by
  apply F.right.pressure quiet free _ thick
  intro i ib ic hit
  apply F.highDegree ib _ ic
  intro eq
  subst i
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hit
  obtain ⟨xr,ax⟩ := Finset.mem_filter.mp hx
  exact Finset.disjoint_left.mp F.dis (Finset.mem_filter.mpr ⟨F.right.ra xr,ax⟩) xr

theorem anchorUse {i} (ix : i ∈ S.X) :
    degreeOn G F.left.R i + degreeOn G F.right.R i + 1 ≤ degreeOn G A i := by
  obtain ⟨r,rl,eq⟩ := S.witness ix
  have ir := (G.symm _ _).trans
    (Finset.mem_filter.mp (show i ∈ nbr G B r by rw [eq]; simp)).2
  let N := F.left.R ∪ F.right.R
  have sub : N ⊆ A := Finset.union_subset F.left.ra F.right.ra
  have miss : r ∉ N := fun h => (Finset.mem_union.mp h).elim
    (fun l => (Finset.mem_sdiff.mp (F.lSub l)).2 rl)
    (fun w => (Finset.mem_sdiff.mp (F.rSub w)).2 rl)
  have bound := degreeMono G (Finset.insert_subset (S.la rl) sub) i
  rw [degreeAdd G N r i miss,bitBy G _ _ ir] at bound
  rw [← degreeSum G _ _ F.dis]
  unfold N at bound
  omega

theorem oneThin (quiet : ¬ ∃ w, F.right.Intruder w)
    (fl : Disjoint F.left.R ({p,q} : Nodes n))
    (fr : Disjoint F.right.R ({p,q} : Nodes n)) :
    ∃ x ∈ F.left.R ∪ F.right.R, degreeOn G A x ≤ 1 := by
  by_contra no
  obtain ⟨i,ix,l⟩ := F.pressureLeft fl (by
    intro x h
    by_contra small
    exact no ⟨x,Finset.mem_union_left _ h,by omega⟩)
  obtain ⟨j,jx,r⟩ := F.pressureRight quiet fr (by
    intro x h
    by_contra small
    exact no ⟨x,Finset.mem_union_right _ h,by omega⟩)
  have eq := Finset.card_le_one.mp F.anchorCap i ix j jx
  subst j
  have safe := S.bSafe (S.xb ix)
  rw [S.offB (S.xb ix)] at safe
  have use := F.anchorUse ix
  omega

#print axioms pressureLeft
#print axioms pressureRight
#print axioms oneThin

end BlueDuo
end Formal384b.Anchored
