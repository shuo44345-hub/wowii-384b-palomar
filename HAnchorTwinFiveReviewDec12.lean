module

public import HAnchorTwinAlertReviewDec12
public import HAnchorTwinOrdinaryDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

theorem five (lt : F.M < m) : F.rest.card = 0 := by
  have wide := S.width
  have one := F.anchorCap
  have two := F.deltaLe
  unfold M at lt
  obtain ⟨ux,vx,uv⟩ := F.twoMates (by omega)
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro z zk
  have zx := F.restAnchor zk
  have zb := S.xb zx
  have za : z ≠ a := fun h => F.left.fx (h ▸ zx)
  have zc : z ≠ c := fun h => F.right.fx (h ▸ zx)
  have zu : z ≠ u := fun h => ux (h ▸ zx)
  have zv : z ≠ v := fun h => vx (h ▸ zx)
  have az : G.adj a z ≠ true := by
    intro e
    have h : z ∈ nbr G B a := Finset.mem_filter.mpr ⟨zb,e⟩
    rw [F.left.mate,Finset.mem_singleton] at h
    exact zu h
  have cz : G.adj c z ≠ true := by
    intro e
    have h : z ∈ nbr G B c := Finset.mem_filter.mpr ⟨zb,e⟩
    rw [F.right.mate,Finset.mem_singleton] at h
    exact zv h
  have uz : G.adj u z ≠ true := fun e =>
    za (S.quiet F.left.zero u F.left.gb ux z a e ((G.symm _ _).trans F.left.fg)
      (S.cut.toRule.swap.out zb) (S.cut.toRule.swap.out F.left.fb))
  have vz : G.adj v z ≠ true := fun e =>
    zc (S.quiet F.left.zero v F.right.gb vx z c e ((G.symm _ _).trans F.right.fg)
      (S.cut.toRule.swap.out zb) (S.cut.toRule.swap.out F.right.fb))
  let E : Nodes n := {z,a,c,u,v}
  have es : E ⊆ B := Finset.insert_subset zb (Finset.insert_subset F.left.fb
    (Finset.insert_subset F.right.fb (Finset.insert_subset F.left.gb
      (Finset.singleton_subset_iff.mpr F.right.gb))))
  have size : E.card = 5 := by
    simp [E,za,zc,zu,zv,F.ac,F.left.ne,F.av,F.cu,F.right.ne,uv]
  have sub : nbr G B z ⊆ B \ E := by
    intro x h
    obtain ⟨xb,zx'⟩ := Finset.mem_filter.mp h
    have xz := (G.symm _ _).trans zx'
    refine Finset.mem_sdiff.mpr ⟨xb,?_⟩
    simp only [E,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨edgeNe G xz,fun e => az (e ▸ xz),fun e => cz (e ▸ xz),
      fun e => uz (e ▸ xz),fun e => vz (e ▸ xz)⟩
  have le : degreeOn G B z ≤ (B \ E).card := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset es,size,S.bSize] at le
  have d := S.total (S.bHigh zb) (S.bOff zb)
  have cross := (Finset.mem_filter.mp (Finset.mem_sdiff.mp zk).1).2
  have high := (memHigh G _).mp (S.bHigh zb)
  have eq : G.degree z = 3 := by omega
  have hi := F.otherLow (S.bHigh zb) za zc
  have prod := G.two_mul_trianglesAt_le_degree_product z
  rw [eq] at prod
  omega

end BlueDuo
#print axioms BlueDuo.five
end Formal384b.Anchored
