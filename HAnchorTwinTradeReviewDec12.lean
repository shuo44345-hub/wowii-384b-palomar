module

public import HAnchorTwinPoolReviewDec12
public import HEvenSameTrialDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

open H11Strict.Even (degreeTriple degreePair)

theorem thirdOff {y : Fin n} (ya : y ∈ A) (yx : y ∉ S.L) : 3 ≤ off G A y := by
  have safe := S.aSafe ya
  by_contra low
  by_cases pin : y ∈ ({p,q} : Nodes n)
  · have eq := S.rootOff _ pin
    exact yx (Finset.mem_filter.mpr ⟨pin,by omega⟩)
  have f : y ∈ flimsy G A B {p,q} := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨ya,pin⟩,by rw [← S.offA ya pin];omega⟩
  rw [Finset.card_eq_zero.mp F.left.zero] at f
  exact Finset.notMem_empty _ f

theorem blockedPair (ww : w ∈ F.W) {i j y : Fin n}
    (ip : i ∈ F.left.R) (jq : j ∈ F.right.R) (ya : y ∈ A)
    (yo : y ∉ ({i,j} : Nodes n))
    (fail : off G A y + degreeOn G {i,j} y < 2 + degreeOn G {a,c,w} y) :
    y ∈ F.right.R ∧ off G A y = 3 ∧ G.adj y w = true ∧ G.adj y j ≠ true := by
  obtain ⟨wb,wx,wa,wc,_,_⟩ := F.wInfo ww
  have ij : i ≠ j := fun e => Finset.disjoint_left.mp F.dis ip (e.symm ▸ jq)
  rw [degreeTriple G _ F.ac wa.symm wc.symm,degreePair G _ ij] at fail
  have no : y ∉ S.L := by
    intro yl
    rw [bitOff G y a (fun e => F.left.fx (S.light yl F.left.fb e)),
      bitOff G y c (fun e => F.right.fx (S.light yl F.right.fb e)),
      bitOff G y w (fun e => wx (S.light yl wb e))] at fail
    have safe := S.aSafe ya; omega
  have high := F.thirdOff ya no
  have la := bitLe G y a
  have lc := bitLe G y c
  have lw := bitLe G y w
  by_cases hit : G.adj y a = true
  · have yp : y ∈ F.left.R := Finset.mem_filter.mpr ⟨ya,(G.symm _ _).trans hit⟩
    have yn : y ≠ i := fun e => yo (Finset.mem_insert.mpr (.inl e))
    have miss : G.adj y c ≠ true := fun e => Finset.disjoint_left.mp F.dis yp
      (Finset.mem_filter.mpr ⟨ya,(G.symm _ _).trans e⟩)
    rw [bitBy _ _ _ (F.clique yp ip yn),bitOff _ _ _ miss] at fail
    omega
  rw [bitOff _ _ _ hit] at fail
  refine ⟨Finset.mem_filter.mpr ⟨ya,(G.symm _ _).trans (edgeOfBit _ _ _ (by omega))⟩,
    by omega,edgeOfBit _ _ _ (by omega),?_⟩
  intro e
  rw [bitBy _ _ _ e] at fail;omega

theorem exchange (ww : w ∈ F.W) {i j : Fin n} (ip : i ∈ F.left.R)
    (jq : j ∈ F.right.R) (iw : G.adj i w = true) (jw : G.adj j w = true) :
    ∃ y ∈ F.right.R, y ≠ j ∧ off G A y = 3 ∧ G.adj y w = true ∧ G.adj y j ≠ true := by
  obtain ⟨wb,_,wa,wc,wu,wv⟩ := F.wInfo ww
  let X : Nodes n := {a,c,w}
  let K : Nodes n := {i,j}
  let N := X ∪ (A \ K)
  have ij : i ≠ j := fun e => Finset.disjoint_left.mp F.dis ip (e.symm ▸ jq)
  have sub : X ⊆ B := Finset.insert_subset F.left.fb (Finset.insert_subset F.right.fb
    (Finset.singleton_subset_iff.mpr wb))
  have ks : K ⊆ A := Finset.insert_subset (F.left.ra ip)
    (Finset.singleton_subset_iff.mpr (F.right.ra jq))
  have ko {x : Fin n} (xk : x ∈ K) : x ∉ N := fun h =>
    (Finset.mem_union.mp h).elim (fun l => S.cut.toRule.out (ks xk) (sub l))
      (fun r => (Finset.mem_sdiff.mp r).2 xk)
  have bo {z : Fin n} (zb : z ∈ B) (zx : z ∉ X) : z ∉ N := fun h =>
    (Finset.mem_union.mp h).elim zx (fun r => S.cut.toRule.swap.out zb (Finset.mem_sdiff.mp r).1)
  have io : i ∉ N := ko (by simp [K])
  have jo : j ∉ N := ko (by simp [K])
  have dis : Disjoint X (A \ K) := S.cut.apart.symm.mono sub Finset.sdiff_subset
  by_contra none
  have cap := S.small N (by
    intro y h
    rcases Finset.mem_union.mp h with yx | rest
    · simp only [X,Finset.mem_insert,Finset.mem_singleton] at yx
      rcases yx with rfl | rfl | rfl
      · have ui : u ≠ i := fun e => S.cut.toRule.swap.out F.left.gb (e.symm ▸ F.left.ra ip)
        exact twoGuards ui F.left.fg (Finset.mem_filter.mp ip).2
          (bo F.left.gb (by simp [X,F.left.ne.symm,F.cu.symm,wu.symm])) io
      · have vj : v ≠ j := fun e => S.cut.toRule.swap.out F.right.gb (e.symm ▸ F.right.ra jq)
        exact twoGuards vj F.right.fg (Finset.mem_filter.mp jq).2
          (bo F.right.gb (by simp [X,F.right.ne.symm,F.av.symm,wv.symm])) jo
      · exact twoGuards ij ((G.symm _ _).trans iw) ((G.symm _ _).trans jw) io jo
    obtain ⟨ya,yo⟩ := Finset.mem_sdiff.mp rest
    have enough : 2 + degreeOn G X y ≤ off G A y + degreeOn G K y := by
      by_contra bad
      obtain ⟨yr,d,yw,yj⟩ := F.blockedPair ww ip jq ya yo (lt_of_not_ge bad)
      exact none ⟨y,yr,(fun e => yo (by simp [K,e])),d,yw,yj⟩
    have eq := degreeOff G N y
    unfold N at eq ⊢
    rw [degreeSum G _ _ dis] at eq
    have old := degreeOff G A y
    have split := degreeSum G K (A \ K) Finset.disjoint_sdiff y
    rw [Finset.union_sdiff_of_subset ks] at split
    omega)
  have x3 : X.card = 3 := by simp [X,F.ac,wa.symm,wc.symm]
  have k2 : K.card = 2 := by simp [K,ij]
  unfold N at cap
  rw [Finset.card_union_of_disjoint dis,Finset.card_sdiff_of_subset ks,S.aSize,x3,k2] at cap
  omega

end BlueDuo
#print axioms BlueDuo.exchange
end Formal384b.Anchored
