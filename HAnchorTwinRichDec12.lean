module

public import HAnchorTwinTradeReviewDec12
public import HAnchorExactDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}

theorem denseCenters (G : Graph n) (N D : Nodes n) (few : D.card ≤ 4)
    (thin : ∀ x ∈ N, x ∉ D → degreeOn G N x ≤ 1)
    (dense : N.card < edgeCount G N) : D.card = 4 ∧ D ⊆ N ∧ 5 ≤ edgeCount G D := by
  let C := D ∩ N
  have sub : C ⊆ N := Finset.inter_subset_right
  have cd : C ⊆ D := Finset.inter_subset_left
  have h := charges G (show Disjoint C (N \ C) from Finset.disjoint_sdiff)
  rw [Finset.union_sdiff_of_subset sub] at h
  have row (x : Fin n) (hx : x ∈ N \ C) : degreeOn G N x ≤ 1 := by
    obtain ⟨xn,xc⟩ := Finset.mem_sdiff.mp hx
    exact thin x xn (fun xd => xc (Finset.mem_inter.mpr ⟨xd,xn⟩))
  have le := Finset.sum_le_sum row
  rw [show (∑ _ ∈ N \ C, (1:Nat)) = (N \ C).card by simp] at le
  have size := Finset.card_sdiff_add_card_eq_card sub
  have diff : C.card < edgeCount G C := by omega
  have cap := Finset.card_le_card cd
  have four : C.card = 4 := by
    by_contra bad
    have eb := edgeBound G C
    have prod := Nat.mul_le_mul (le_refl C.card) (show C.card-1 ≤ 2 by omega)
    omega
  have eq : C = D := Finset.eq_of_subset_of_card_le cd (by omega)
  rw [← eq]
  exact ⟨four,sub,by omega⟩

structure RichPair (G : Graph n) (P H N : Nodes n) : Prop where
  four : (P ∪ H).card = 4
  take : P ∪ H ⊆ N
  dense : 5 ≤ edgeCount G (P ∪ H)

theorem RichPair.reach {P H N : Nodes n} (D : RichPair G P H N)
    (pins : P.card = 2) (pair : H.card = 2) {r : Fin n} (rp : r ∈ P) : ∃ x ∈ H, G.adj r x = true := by
  by_contra miss
  let C := P ∪ H
  have rc : r ∈ C := Finset.mem_union.mpr (Or.inl rp)
  have bound : degreeOn G C r ≤ 1 := by
    have sub : nbr G C r ⊆ C \ insert r H := by
      intro y hy
      obtain ⟨yc,ry⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_sdiff.mpr ⟨yc,fun h => (Finset.mem_insert.mp h).elim
        (edgeNe G ry).symm (fun yh => miss ⟨y,yh,ry⟩)⟩
    have rh : r ∉ H := by
      intro h
      have eq := Finset.card_union_add_card_inter P H
      have pos : 0 < (P ∩ H).card := Finset.card_pos.mpr ⟨r,Finset.mem_inter.mpr ⟨rp,h⟩⟩
      rw [D.four,pins,pair] at eq
      omega
    have inc : insert r H ⊆ C := Finset.insert_subset rc Finset.subset_union_right
    have sz := Finset.card_sdiff_add_card_eq_card inc
    rw [Finset.card_insert_of_notMem rh,pair,show C.card = 4 from D.four] at sz
    exact (Finset.card_le_card sub).trans (by omega)
  have e := H11Strict.edgeErase G rc
  have eb := edgeBound G (C.erase r)
  rw [Finset.card_erase_of_mem rc,show C.card = 4 from D.four] at eb
  have dense : 5 ≤ edgeCount G C := D.dense
  omega

namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

theorem noLight (empty : S.X.card = 0) : S.L.card = 0 := by
  by_contra ne
  obtain ⟨r,rl⟩ := Finset.card_pos.mp (show 0 < S.L.card by omega)
  obtain ⟨b,bb,rb⟩ := S.cut.red r (Finset.mem_filter.mp rl).1
  have h := Finset.card_pos.mpr ⟨b,S.light rl bb rb⟩
  omega

theorem thinOutside (empty : S.X.card = 0) {x : Fin n} (xa : x ∈ A)
    (xp : x ∉ ({p,q} : Nodes n)) (out : x ∉ F.left.R ∪ F.right.R) : Thin G B x := by
  apply S.a_thin x xa xp
  intro xe
  have pos : 0 < (S.E \ (F.left.R ∪ F.right.R)).card := Finset.card_pos.mpr ⟨x,Finset.mem_sdiff.mpr ⟨xe,out⟩⟩
  have le := F.uncovered.trans (Finset.card_le_card F.restAnchor)
  omega

theorem isoA (ww : w ∈ F.W) (iso : degreeOn G B w = 0) :
    nbr G Finset.univ w = nbr G A w := by
  ext x
  simp only [nbr,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨fun wx => ⟨?_,wx⟩,And.right⟩
  have wb := F.wB ww
  have hi := S.highOnly (S.bHigh wb) (S.bOff wb) x wx
  rw [← S.cut.cover] at hi
  refine (Finset.mem_union.mp hi).resolve_right (fun xb => ?_)
  have pos : 0 < degreeOn G B w := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨xb,wx⟩⟩
  omega

theorem richSide (empty : S.X.card = 0) (ww : w ∈ F.W) (iso : degreeOn G B w = 0)
    (H O : Nodes n) (pair : H.card = 2) (other : O.card = 2)
    (oa : O ⊆ A) (side : H ∪ O = F.left.R ∪ F.right.R)
    (miss : ∀ x ∈ O, G.adj x w ≠ true) (hi : 2*m-7 < G.trianglesAt w) :
    RichPair G {p,q} H (nbr G A w) ∧ G.trianglesAt w ≤ m+1 := by
  let N := nbr G A w
  let D : Nodes n := {p,q} ∪ H
  have sub : N ⊆ A \ O := fun x h =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).1,
      fun xo => miss x xo ((G.symm _ _).trans (Finset.mem_filter.mp h).2)⟩
  have sz := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset oa,S.aSize,other] at sz
  have rank : G.trianglesAt w = edgeCount G N := by unfold N; rw [trueRank,F.isoA ww iso]
  have width := S.width
  have few : D.card ≤ 4 := by
    have le := Finset.card_union_le ({p,q} : Nodes n) H
    rw [pair,show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at le
    exact le
  have thin (x : Fin n) (xn : x ∈ N) (xd : x ∉ D) : degreeOn G N x ≤ 1 := by
    obtain ⟨xa,xo⟩ := Finset.mem_sdiff.mp (sub xn)
    have out : x ∉ F.left.R ∪ F.right.R := by
      rw [← side]
      exact fun h => (Finset.mem_union.mp h).elim
        (fun xh => xd (Finset.mem_union.mpr (Or.inr xh))) xo
    exact (F.thinOutside empty xa (fun xp => xd (Finset.mem_union.mpr (Or.inl xp))) out).internal
      (S.cut.apart.mono (show N ⊆ A from Finset.filter_subset _ _) (Finset.Subset.refl _))
  obtain ⟨four,all,dense⟩ := denseCenters G N D few thin (by omega)
  have ge := Finset.card_le_card all
  have le := sparseFour G N D (by omega) few thin
  exact ⟨⟨four,all,dense⟩,by omega⟩

end BlueDuo
#print axioms denseCenters
#print axioms RichPair.reach
#print axioms BlueDuo.richSide
end Formal384b.Anchored
