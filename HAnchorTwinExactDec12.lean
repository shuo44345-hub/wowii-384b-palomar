module

public import HAnchorTwinCheapDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BFrame
variable (F : BFrame S f g)
include F
theorem thirdExact (v : Fin n) (vv : v ∈ F.V) (vf : v ≠ f)
    (a : Fin n) (ar : a ∈ F.R) (ap : a ∉ ({p,q} : Nodes n))
    (none : ∀ c ∈ F.R, G.adj a c ≠ true) (nb : nbr G B a = {f,g,v}) :
    5 + bit G g v < G.trianglesAt a →
    (nbr G A a).card = 2 ∧
    (∀ i ∈ nbr G A a, ∀ j ∈ nbr G A a, i ≠ j → G.adj i j = true) ∧
    (∀ i ∈ nbr G A a, G.adj g i = true) ∧
    (∀ i ∈ nbr G A a, G.adj v i = true) := by
  let N := nbr G A a
  have vg := F.vg vv
  have d : degreeOn G B a = 3 := by
    change (nbr G B a).card = 3
    rw [nb]
    simp [F.ne,vf.symm,vg.symm]
  have strict := S.strictA a (F.ra ar) ap
  have small : N.card ≤ 2 := by change degreeOn G A a ≤ 2; omega
  have sub : N ⊆ A := Finset.filter_subset _ _
  have no : degreeOn G N f = 0 := by
    apply FreeEar.isolated
    intro x xn fx
    obtain ⟨xa,ax⟩ := Finset.mem_filter.mp xn
    exact none x (Finset.mem_filter.mpr ⟨xa,fx⟩) ax
  have split : nbr G Finset.univ a = insert f (insert g (insert v N)) := by
    have all : nbr G Finset.univ a = nbr G (actualHigh G) a := by
      ext x
      simp only [nbr,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun e => ⟨S.highOnly (S.aHigh (F.ra ar)) ap _ e,e⟩,And.right⟩
    rw [all,← S.cut.cover,Finset.union_comm]
    change (B ∪ A).filter _ = _
    rw [Finset.filter_union]
    change nbr G B a ∪ N = _
    rw [nb]
    simp
  have fv : f ∉ N := fun h => S.cut.toRule.swap.out F.fb (sub h)
  have gn : g ∉ N := fun h => S.cut.toRule.swap.out F.gb (sub h)
  have vn : v ∉ N := fun h => S.cut.toRule.swap.out (F.vb vv) (sub h)
  have foff : f ∉ insert g (insert v N) := by simp [F.ne,vf.symm,fv]
  have goff : g ∉ insert v N := by simp [vg.symm,gn]
  rw [trueRank,split,edgeInsert G _ _ foff,edgeInsert G _ _ goff,edgeInsert G _ _ vn,
    degreeAdd G _ _ _ goff,degreeAdd G N v f vn,degreeAdd G N v g vn,
    bitBy G _ _ F.fg,bitOff G f v (F.vf vv),no]
  have gv : degreeOn G N g ≤ N.card := Finset.card_filter_le _ _
  have vv' : degreeOn G N v ≤ N.card := Finset.card_filter_le _ _
  have le := edgeBound G N
  have prod := Nat.mul_le_mul small (show N.card-1 ≤ 1 by omega)
  intro big
  have eq : N.card = 2 := by omega
  refine ⟨eq,?_,?_,?_⟩
  · exact completeOfFull G N (by omega)
  · exact allNeighbors G N g (by omega)
  exact allNeighbors G N v (by omega)

#print axioms thirdExact

end BFrame
end Formal384b.Anchored
