module

public import H11FiveBlindDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Five
open H11Rank
variable {n : Nat} {G : Graph n}
open Cycle
namespace Case
variable (B : Case G)

theorem sparing : ∃ i ∈ B.T, degreeOn G B.S i = 0 ∧ B.S.card + degreeOn G B.E i ≤ 1 := by
  have single : (∑ i ∈ B.T, degreeOn G B.S i) = B.S.card := by
    rw [cross G _ _]
    have eq (p : Fin n) (h : p ∈ B.S) : degreeOn G B.T p = 1 := (Finset.mem_filter.mp h).2
    rw [Finset.sum_congr rfl eq, constantCount]
    simp
  have double : (∑ i ∈ B.T, degreeOn G B.E i) = 2 * B.E.card := by
    rw [cross G _ _]
    have eq (p : Fin n) (h : p ∈ B.E) : degreeOn G B.T p = 2 := (Finset.mem_filter.mp h).2
    rw [Finset.sum_congr rfl eq,constantCount,Nat.mul_comm]
  have charge := B.left.2.2.2
  by_contra no
  have bound (i : Fin n) (it : i ∈ B.T) : 2 ≤ B.S.card +
      (degreeOn G B.S i + degreeOn G B.S i) + degreeOn G B.E i := by
    by_cases zero : degreeOn G B.S i = 0
    · have h : ¬ B.S.card + degreeOn G B.E i ≤ 1 := fun le => no ⟨i,it,zero,le⟩
      omega
    · omega
  have sum := Finset.sum_le_sum bound
  rw [constantCount,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      single,double,constantCount,show B.T.card = 5 from B.five] at sum
  omega

theorem blockedList {i j p : Fin n}
    (zero : degreeOn G B.S i = 0) (pp : p ∈ B.P) (hp : B.blocked i j p)
    (nh : B.d p ≠ 0) : p ∈ B.S ∪ nbr G B.E i ∧ G.adj p j = true := by
  have bound := B.blockSmall hp
  have pj : G.adj p j = true := by
    by_contra no
    have sub : nbr G B.T p ⊆ ({i} : Finset (Fin n)) := by
      intro t h
      obtain ⟨tt,e⟩ := Finset.mem_filter.mp h
      exact Finset.mem_singleton.mpr ((hp t tt e).resolve_right (fun eq => no (eq ▸ e)))
    have cap := Finset.card_le_card sub
    rw [Finset.card_singleton] at cap
    change B.d p ≤ 1 at cap
    have sp : p ∈ B.S := Finset.mem_filter.mpr ⟨pp,by omega⟩
    obtain ⟨t,tt,pt⟩ := B.hasT p (by omega)
    have ti := Finset.mem_singleton.mp (sub (Finset.mem_filter.mpr ⟨tt,pt⟩))
    subst t
    have pos : 0 < degreeOn G B.S i := Finset.card_pos.mpr
      ⟨p,Finset.mem_filter.mpr ⟨sp,(G.symm _ _).trans pt⟩⟩
    omega
  refine ⟨Finset.mem_union.mpr ?_,pj⟩
  by_cases single : B.d p = 1
  · exact Or.inl (Finset.mem_filter.mpr ⟨pp,single⟩)
  right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨pp,by omega⟩,?_⟩
  rw [G.symm i p]
  by_contra no
  have sub : nbr G B.T p ⊆ ({j} : Finset (Fin n)) := by
    intro t h
    obtain ⟨tt,e⟩ := Finset.mem_filter.mp h
    exact Finset.mem_singleton.mpr ((hp t tt e).resolve_left (fun eq => no (eq ▸ e)))
  have cap := Finset.card_le_card sub
  rw [Finset.card_singleton] at cap
  change B.d p ≤ 1 at cap
  omega

theorem pickAvoid {i q : Fin n} (it : i ∈ B.T) (qp : q ∈ B.P)
    (zero : degreeOn G B.S i = 0) (cost : B.S.card + degreeOn G B.E i ≤ 1)
    (many : B.d i + 2 ≤ (B.M.erase i).card)
    (good : 2 ≤ bit G i q + B.d i) (cover : ∀ p ∈ B.Z, p = q ∨ G.adj p q = true) :
    False := by
  let R := B.M.erase i \ nbr G B.T i
  have cap : 1 < R.card := by
    have le := Finset.le_card_sdiff (nbr G B.T i) (B.M.erase i)
    change (B.M.erase i).card - B.d i ≤ R.card at le
    omega
  have small : (B.S ∪ nbr G B.E i).card ≤ 1 :=
    (Finset.card_union_le _ _).trans cost
  have bad (j : Fin n) (jr : j ∈ R) :
      ∃ p ∈ B.S ∪ nbr G B.E i, B.blocked i j p ∧ G.adj p j = true := by
    obtain ⟨h,off⟩ := Finset.mem_sdiff.mp jr
    obtain ⟨ne,jm⟩ := Finset.mem_erase.mp h
    obtain ⟨jt,dj⟩ := Finset.mem_filter.mp jm
    have no : G.adj i j ≠ true := fun e => off (Finset.mem_filter.mpr ⟨jt,e⟩)
    by_contra noBad
    apply B.pick it jt qp ne.symm no good (by omega)
    intro p pp blk
    by_cases z : B.d p = 0
    · exact cover p (Finset.mem_filter.mpr ⟨pp,z⟩)
    obtain ⟨inList,pj⟩ := B.blockedList zero pp blk z
    exact False.elim (noBad ⟨p,inList,blk,pj⟩)
  obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp cap
  obtain ⟨p,hp,blk,_⟩ := bad j hj
  obtain ⟨r,hr,_,rk⟩ := bad k hk
  have pr := Finset.card_le_one.mp small p hp r hr
  subst r
  obtain ⟨ki,km⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1
  exact jk ((blk k (Finset.mem_filter.mp km).1 rk).resolve_left ki).symm

theorem noTen : B.D ≠ 10 := by
  intro ten
  have eq : B.M = B.T := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    have a := B.counts.1
    have d := B.charges.1
    rw [show B.T.card = 5 from B.five]
    change 5 ≤ B.M.card
    omega
  obtain ⟨i,it,zero,cost⟩ := B.sparing
  have im : i ∈ B.M := eq.symm ▸ it
  have di := (Finset.mem_filter.mp im).2
  obtain ⟨q,qp,cover⟩ := B.coverZ
  apply B.pickAvoid it qp zero cost _ (by omega) cover
  rw [eq,Finset.card_erase_of_mem it,show B.T.card = 5 from B.five,di]

#print axioms pickAvoid
#print axioms noTen
end Case
end Formal384b.H11SinglePendant.Five
