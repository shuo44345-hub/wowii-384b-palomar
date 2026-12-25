module

public import HAnchorMixedLooseSixDec12
public import HAnchorMixedTwinsSixDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Mixed.Frame
variable {x u y z : Fin n} (D : Frame m G t p q x u y z A B)
include D

theorem lightRankSix (six : m = 6) {a} (al : a ∈ D.toSolo.L) :
    G.trianglesAt a ≤ D.M := by
  by_cases none : (D.toSolo.T ∩ D.toSolo.X).card = 0
  · exact D.looseCostSix six a al none
  obtain ⟨b,bt⟩ := Finset.card_pos.mp
    (show 0 < (D.toSolo.T ∩ D.toSolo.X).card by omega)
  obtain ⟨tb,bx⟩ := Finset.mem_inter.mp bt
  have bb := D.toSolo.tb tb
  have ap := (Finset.mem_filter.mp al).1
  obtain ⟨c,cb,ac⟩ := D.cut.red a ap
  have cx := D.toSolo.light al cb ac
  have eq := Finset.card_le_one.mp D.toSolo.anchorBound c cx b bx
  subst c
  have cost := D.toSolo.lightCost a al b bb ac
  rw [show degreeOn G A b = 2 from (Finset.mem_filter.mp tb).2] at cost
  let N := nbr G A a
  let C := (({p,q} : Nodes n).erase a) ∪ D.toSolo.E
  let R := N ∩ C
  have small : C.card ≤ 4 := by
    have le := Finset.card_union_le (({p,q} : Nodes n).erase a) D.toSolo.E
    rw [Finset.card_erase_of_mem ap,show ({p,q} : Nodes n).card = 2 by simp [D.ne]] at le
    have es := D.eSize
    have one : (D.toSolo.T ∩ D.toSolo.X).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans D.toSolo.anchorBound
    unfold C
    omega
  have active := FreeEar.count_active G N R (by
    intro i ih j jh ij
    obtain ⟨ia,ai⟩ := Finset.mem_filter.mp ih
    obtain ⟨ja,aj⟩ := Finset.mem_filter.mp jh
    apply Finset.mem_inter.mpr
    refine ⟨ih,Finset.mem_union.mpr ?_⟩
    by_cases ip : i ∈ ({p,q} : Nodes n)
    · exact Or.inl (Finset.mem_erase.mpr ⟨(edgeNe G ai).symm,ip⟩)
    right
    by_contra ie
    have same := D.toSolo.a_thin i ia ip ie a j ((G.symm _ _).trans ai) ij
      (D.cut.toRule.out (D.toSolo.la al)) (D.cut.toRule.out ja)
    exact edgeNe G aj same)
  have r4 : R.card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans small
  change G.trianglesAt a ≤ edgeCount G N + 2 at cost
  unfold M
  by_contra bad
  have enough : 6 ≤ edgeCount G R := by omega
  have four : R.card = 4 := by
    by_contra h
    have cap := edgeBound G R
    have pay := Nat.mul_le_mul (show R.card ≤ 3 by omega) (show R.card - 1 ≤ 2 by omega)
    omega
  have cl := completeOfFull G R (by rw [four]; omega)
  have ar : a ∉ R := by simp [R,N,nbr,G.loopless]
  have see (i : Fin n) (ih : i ∈ R) : G.adj a i = true :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp ih).1).2
  apply D.toSolo.noFiveByTight six (insert a R)
    (Finset.insert_subset (D.toSolo.la al) (fun i h =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1))
    (by rw [Finset.card_insert_of_notMem ar,four]) _ b tb a ap ac
  intro i hi j hj ij
  rcases Finset.mem_insert.mp hi with h | h
  · subst i; exact see j ((Finset.mem_insert.mp hj).resolve_left ij.symm)
  rcases Finset.mem_insert.mp hj with h' | h'
  · subst j; exact (G.symm _ _).trans (see i h)
  exact cl i h j h' ij

theorem tightRankSix (six : m = 6) {b} (bt : b ∈ D.toSolo.T ∩ D.toSolo.X) :
    G.trianglesAt b ≤ D.M := by
  obtain ⟨tb,bx⟩ := Finset.mem_inter.mp bt
  have bb := D.toSolo.tb tb
  obtain ⟨r,rl,only⟩ := D.toSolo.witness bx
  have ra := D.toSolo.la rl
  have rb := (Finset.mem_filter.mp (show b ∈ nbr G B r by rw [only]; simp)).2
  have br : G.adj b r = true := (G.symm _ _).trans rb
  let N := insert r (nbr G B b)
  have narrow : Thin G N b := by
    have force (v : Fin n) (bv : G.adj b v = true) (vo : v ∉ N) :
        v ∈ (nbr G A b).erase r := by
      have hi := D.toSolo.highOnly (D.toSolo.bHigh bb) (D.toSolo.bOff bb) v bv
      rw [← D.cut.cover] at hi
      have va : v ∈ A := (Finset.mem_union.mp hi).resolve_right
        (fun vb => vo (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨vb,bv⟩))))
      exact Finset.mem_erase.mpr ⟨fun e => vo (Finset.mem_insert.mpr (Or.inl e)),
        Finset.mem_filter.mpr ⟨va,bv⟩⟩
    have card := Finset.card_erase_of_mem (show r ∈ nbr G A b from Finset.mem_filter.mpr ⟨ra,br⟩)
    rw [show (nbr G A b).card = 2 from (Finset.mem_filter.mp tb).2] at card
    intro v w bv bw vo wo
    exact Finset.card_le_one.mp card.le v (force v bv vo) w (force w bw wo)
  have rm (v : Fin n) (vn : v ∈ N) (rv : G.adj r v = true) : False := by
    rcases Finset.mem_insert.mp vn with e | h
    · subst v; simp [G.loopless] at rv
    obtain ⟨vb,bv⟩ := Finset.mem_filter.mp h
    have hit : v ∈ nbr G B r := Finset.mem_filter.mpr ⟨vb,rv⟩
    rw [only,Finset.mem_singleton] at hit
    exact edgeNe G bv hit.symm
  have cover := FreeEar.count_active G N D.K (by
    intro v vn w wn vw
    have ne : v ≠ r := by intro e; subst v; exact rm w wn vw
    have ne' : w ≠ r := by intro e; subst w; exact rm v vn ((G.symm _ _).trans vw)
    obtain ⟨vb,bv⟩ := Finset.mem_filter.mp ((Finset.mem_insert.mp vn).resolve_left ne)
    obtain ⟨wb,bw⟩ := Finset.mem_filter.mp ((Finset.mem_insert.mp wn).resolve_left ne')
    have vx : v ∉ D.toSolo.X := fun h => edgeNe G bv
      (Finset.card_le_one.mp D.toSolo.anchorBound b bx v h)
    by_contra vk
    have vv : v ∈ D.V := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨vb,vx⟩,vk⟩
    exact edgeNe G bw (D.vThin vv b w ((G.symm _ _).trans bv) vw
      (D.cut.toRule.swap.out bb) (D.cut.toRule.swap.out wb)))
  have ek := edgeBound G D.K
  rw [D.kSize] at ek
  have pay := narrow.bound
  have sub : nbr G B b ⊆ B.erase b := by
    intro i hi
    obtain ⟨ib,bi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨(edgeNe G bi).symm,ib⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem bb,D.toSolo.bSize] at cap
  have ins : N.card ≤ (nbr G B b).card + 1 := Finset.card_insert_le _ _
  unfold M
  omega

end Mixed.Frame
#print axioms Mixed.Frame.lightRankSix
#print axioms Mixed.Frame.tightRankSix
end Formal384b.Anchored
