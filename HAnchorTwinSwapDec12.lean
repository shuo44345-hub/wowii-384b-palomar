module

public import HAnchorTwinQuietDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

variable {b k : Fin n}

/-- A fragile B-site, its mate and a B-isolate cannot all be omitted against the same two guards. -/
theorem richMiss (empty : S.X.card = 0) (Z : BFrame S b k)
    (ww : w ∈ F.W) (iso : degreeOn G B w = 0) (wb : w ≠ b) (wk : w ≠ k)
    (O : Nodes n) (side : Z.R ∪ O = F.left.R ∪ F.right.R)
    (miss : ∀ x ∈ O, G.adj x w ≠ true)
    (rich : RichPair G {p,q} Z.R (nbr G A w)) :
    ∃ x ∈ Z.R, G.adj x k ≠ true := by
  by_contra none
  let X : Nodes n := {b,k,w}
  let N := X ∪ (A \ Z.R)
  have sub : X ⊆ B := Finset.insert_subset Z.fb (Finset.insert_subset Z.gb
    (Finset.singleton_subset_iff.mpr (F.wB ww)))
  have ko {x : Fin n} (xk : x ∈ Z.R) : x ∉ N := fun h =>
    (Finset.mem_union.mp h).elim (fun l => S.cut.toRule.out (Z.ra xk) (sub l))
      (fun r => (Finset.mem_sdiff.mp r).2 xk)
  have dis : Disjoint X (A \ Z.R) := S.cut.apart.symm.mono sub Finset.sdiff_subset
  have all (y : Fin n) (yx : y ∈ X) (r : Fin n) (hr : r ∈ Z.R) : G.adj y r = true := by
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at yx
    rcases yx with rfl | rfl | rfl
    · exact (Finset.mem_filter.mp hr).2
    · exact (G.symm _ _).trans (Classical.byContradiction fun h => none ⟨r,hr,h⟩)
    · exact (Finset.mem_filter.mp (rich.take (Finset.mem_union.mpr (Or.inr hr)))).2
  have cap := S.small N (by
    intro y h
    rcases Finset.mem_union.mp h with yx | rest
    · obtain ⟨i,ip⟩ := Finset.card_pos.mp (show 0 < Z.R.card by rw [Z.rSize]; decide)
      obtain ⟨j,jp,ji⟩ := Z.other i ip
      exact twoGuards ji (all y yx j jp) (all y yx i ip) (ko jp) (ko ip)
    obtain ⟨ya,yo⟩ := Finset.mem_sdiff.mp rest
    have enough : 2 + degreeOn G X y ≤ off G A y + degreeOn G Z.R y :=
      F.keepRest empty Z ww iso wb wk O side miss rich ya yo
    have eq := degreeOff G N y
    unfold N at eq ⊢
    rw [degreeSum G _ _ dis] at eq
    have old := degreeOff G A y
    have split := degreeSum G Z.R (A \ Z.R) Finset.disjoint_sdiff y
    rw [Finset.union_sdiff_of_subset Z.ra] at split
    omega)
  have x3 : X.card = 3 := by simp [X,Z.ne,wb.symm,wk.symm]
  unfold N at cap
  rw [Finset.card_union_of_disjoint dis,Finset.card_sdiff_of_subset Z.ra,S.aSize,x3,Z.rSize] at cap
  omega

theorem richRight (x0 : S.X.card = 0) (ww : w ∈ F.W) (iso : degreeOn G B w = 0)
    (miss : (∀ x ∈ F.left.R, G.adj x w ≠ true) ∨ (∀ x ∈ F.right.R, G.adj x w ≠ true))
    (hi : 2*m-7 < G.trianglesAt w) :
    (∃ x ∈ F.right.R, G.adj x v ≠ true) ∧ G.trianglesAt w ≤ m+1 := by
  obtain ⟨_,_,wa,wc,wu,wv⟩ := F.wInfo ww
  rcases miss with miss | miss
  · obtain ⟨rich,le⟩ := F.richSide x0 ww iso F.right.R F.left.R F.right.rSize
      F.left.rSize F.left.ra (Finset.union_comm _ _) miss hi
    exact ⟨F.richMiss x0 F.right ww iso wc wv F.left.R (Finset.union_comm _ _) miss rich,le⟩
  · obtain ⟨rich,_⟩ := F.richSide x0 ww iso F.left.R F.right.R F.left.rSize
      F.right.rSize F.right.ra rfl miss hi
    obtain ⟨x,hx,xu⟩ := F.richMiss x0 F.left ww iso wa wu F.right.R rfl miss rich
    have cl := fullLink G Finset.univ a (Finset.mem_univ _)
      (fun _ _ _ _ _ => Finset.mem_univ _) (by
        rw [degreeAll,(S.rankB a F.left.ff).2.2.1,F.top])
    exact False.elim (xu (cl x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩)
      u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,F.left.fg⟩)
      (fun e => S.cut.toRule.out (F.left.ra hx) (e.symm ▸ F.left.gb))))

end BlueDuo
#print axioms BlueDuo.richMiss
#print axioms BlueDuo.richRight
end Formal384b.Anchored
