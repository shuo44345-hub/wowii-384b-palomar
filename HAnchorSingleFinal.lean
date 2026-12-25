module

public import HAnchorSingleTight
public import HAnchorSharedDec12

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

include D

theorem noClear (only : D.X.card ≤ 1) (clear : a ∉ D.E) : False := by
  have width := D.width
  let F := D.exceptions ∪ D.Special
  have cF : F.card ≤ D.exceptions.card + D.Special.card := Finset.card_union_le _ _
  have c0 := D.exceptionCap
  have c1 := D.fewSpecial clear
  have c2 := D.ctrSize
  have left (x) (xa : x ∈ A) (xf : x ∉ F) : G.trianglesAt x ≤ 2*m-4 := by
    rcases D.outside xa (fun h => xf (Finset.mem_union_left _ h)) with lo|⟨free,ordinary⟩
    · omega
    exact D.thinRank only xa free ordinary (fun h => xf (Finset.mem_union_right _ h))
  by_cases some : D.Special.Nonempty
  · obtain ⟨x,xs⟩ := some
    apply D.impossible (2*m-4) F D.X (by omega) (by omega) left
    intro y yb yx
    by_cases center : y ∈ D.Ctr
    · have cheap := D.specialRank clear xs center
      omega
    exact D.yRank only clear y (D.inY yb center yx)
  have empty := Finset.not_nonempty_iff_eq_empty.mp some
  rw [empty,Finset.card_empty] at cF
  have add := Finset.card_union_le D.Ctr D.X
  apply D.impossible (2*m-4) F (D.Ctr ∪ D.X) (by omega) (by omega) left
  intro y yb out
  exact D.yRank only clear y (D.inY yb (fun h => out (Finset.mem_union_left _ h))
    (fun h => out (Finset.mem_union_right _ h)))

theorem noHit (only : D.X.card ≤ 1) (hit : a ∈ D.E) : False := by
  obtain ⟨z,zt,za⟩ := (Finset.mem_filter.mp hit).2
  have zc := (D.centers z).mpr ⟨D.tb zt,(G.symm _ _).trans za⟩
  have sub : D.X ⊆ D.Ctr := by
    intro i ix
    have eq := Finset.card_le_one.mp only i ix z (D.tx zt)
    exact eq.symm ▸ zc
  have width := D.width
  have c0 := D.exceptionCap
  have c2 := D.ctrSize
  have t0 := Finset.card_pos.mpr (show D.T.Nonempty from ⟨_,zt⟩)
  have tl := D.tLe
  have xl := D.xLe
  have size : (B \ D.T).card = m-1 := by
    rw [Finset.card_sdiff_of_subset D.tb,D.toSolo.bSize]
    omega
  have bound := smallPool G (B \ D.T) D.Ctr 2 (by omega) c2.le (by
    intro y yh out
    have yb := (Finset.mem_sdiff.mp yh).1
    exact (D.cleanB (D.inY yb out (fun h => out (sub h)))).internal
      (D.cut.apart.symm.mono_left Finset.sdiff_subset))
  apply D.impossible (2*m-3) D.exceptions D.Ctr (by omega) (by omega)
  · intro x xa out
    rcases D.outside xa out with lo|⟨free,ordinary⟩
    · omega
    have lim := (D.aThin xa free ordinary).bound
    omega
  intro y yb out
  have lim := (D.yThin (D.inY yb out (fun h => out (sub h)))).bound
  have pb := D.pBudget
  have ps := D.pSize
  omega

theorem reject : False := by
  have only : D.X.card ≤ 1 := by
    by_cases two : D.L.card = 2
    · exact D.toSolo.singleAnchor two
    have l := D.lSize
    have h := D.xLe
    omega
  by_cases hit : a ∈ D.E
  · exact D.noHit only hit
  exact D.noClear only hit

#print axioms noClear
#print axioms noHit
#print axioms reject

end Frame
end Formal384b.Anchored.SingleA


namespace Formal384b.Anchored
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

theorem Solo.singleA (S : Solo m G t p q A B)
    (one : (flimsy G A B {p,q}).card = 1)
    (zero : (flimsy G B A (anchors G {p,q} B)).card = 0) : False := by
  obtain ⟨a,u,b,c,D⟩ := SingleA.construct S one zero
  exact D.reject

#print axioms Solo.singleA
end Formal384b.Anchored
