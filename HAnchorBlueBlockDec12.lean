module

public import HAnchorBlueRanksDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}

namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem unexposedThin {x} (xu : x ∈ S.unexposed) : Thin G B x :=
  S.a_thin x (S.unexposedA xu) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp xu).1).2
    (Finset.mem_sdiff.mp xu).2

theorem lightAttachment (r : Fin n) (rl : r ∈ S.L) (z : Fin n)
    (only : nbr G B r = {z}) (x : Fin n) (xu : x ∈ S.unexposed)
    (rx : G.adj r x = true) : G.adj z x = true := by
  obtain ⟨v,rv,xv⟩ := S.C.paid r x rx
  have vb : v ∈ B := by
    by_contra vo
    exact edgeNe G rv (S.unexposedThin xu r v ((G.symm _ _).trans rx) xv
      (S.cut.toRule.out (S.la rl)) vo)
  have vz : v ∈ nbr G B r := Finset.mem_filter.mpr ⟨vb,rv⟩
  rw [only,Finset.mem_singleton] at vz
  subst v
  exact (G.symm _ _).trans xv

end Solo

variable {S : Solo m G t p q A B}
namespace Blue
variable (F : Blue S f g)
include F

theorem leafBlocker (r : Fin n) (rl : r ∈ S.L) (z : Fin n)
    (only : nbr G B r = {z}) (big : 3 < degreeOn G A z)
    (x w : Fin n) (xu : x ∈ S.unexposed) (wu : w ∈ S.unexposed)
    (rx : G.adj r x = true) (rw' : G.adj r w = true) (ne : x ≠ w)
    (y : Fin n) (hy : y ∈ blocks G A B x w) : G.trianglesAt y ≤ 3 := by
  obtain ⟨yb,three,yx,yw⟩ := Finset.mem_filter.mp hy
  have yz : y ≠ z := by intro e; subst y; omega
  have yr : G.adj y r ≠ true := by
    intro e
    have h : y ∈ nbr G B r := Finset.mem_filter.mpr ⟨yb,(G.symm _ _).trans e⟩
    rw [only,Finset.mem_singleton] at h
    exact yz h
  have zb := (Finset.mem_filter.mp (show z ∈ nbr G B r by rw [only]; simp)).1
  have rz := (Finset.mem_filter.mp (show z ∈ nbr G B r by rw [only]; simp)).2
  have out : y ∉ S.X := fun h =>
    yz (Finset.card_le_one.mp S.anchorBound y h z (S.light rl zb rz))
  let N := nbr G A y
  have size : N.card = 3 := three
  have xn : x ∈ N := Finset.mem_filter.mpr ⟨S.unexposedA xu,yx⟩
  have wn : w ∈ N.erase x := Finset.mem_erase.mpr
    ⟨ne.symm,Finset.mem_filter.mpr ⟨S.unexposedA wu,yw⟩⟩
  have ex (a : Fin n) (au : a ∈ S.unexposed) (ra : G.adj r a = true)
      (b : Fin n) (bn : b ∈ N) (ab : G.adj a b = true) : False := by
    obtain ⟨ba,yb'⟩ := Finset.mem_filter.mp bn
    have eq := S.unexposedThin au r b ((G.symm _ _).trans ra) ab
      (S.cut.toRule.out (S.la rl)) (S.cut.toRule.out ba)
    subst b; exact yr yb'
  have charge := FreeEar.count_active G N ((N.erase x).erase w) (by
    intro a an b bn ab
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,an⟩⟩
    · intro e; subst a; exact ex w wu rw' b bn ab
    · intro e; subst a; exact ex x xu rx b bn ab)
  have tiny := edgeBound G ((N.erase x).erase w)
  rw [Finset.card_erase_of_mem wn,Finset.card_erase_of_mem xn,size] at tiny
  have rank : G.trianglesAt y ≤ edgeCount G N + N.card :=
    ((F.thin yb out).restrict (S := N) (fun b ba yb' => Finset.mem_filter.mpr ⟨ba,yb'⟩)).bound
  omega

theorem oneLeaf (r : Fin n) (rl : r ∈ S.L) (z : Fin n)
    (only : nbr G B r = {z}) (big : 3 < degreeOn G A z) :
    (nbr G A r ∩ S.unexposed).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx w hw
  obtain ⟨xn,xu⟩ := Finset.mem_inter.mp hx
  obtain ⟨wn,wu⟩ := Finset.mem_inter.mp hw
  obtain ⟨xa,rx⟩ := Finset.mem_filter.mp xn
  obtain ⟨wa,rw'⟩ := Finset.mem_filter.mp wn
  obtain ⟨xp,xe⟩ := Finset.mem_sdiff.mp xu
  obtain ⟨wp,we⟩ := Finset.mem_sdiff.mp wu
  by_contra ne
  have pos (a : Fin n) (ra : G.adj r a = true) : 1 ≤ degreeOn G A a :=
    Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨S.la rl,(G.symm _ _).trans ra⟩⟩
  have miss : G.adj x w ≠ true := fun hit =>
    edgeNe G rw' (S.unexposedThin xu r w ((G.symm _ _).trans rx) hit
      (S.cut.toRule.out (S.la rl)) (S.cut.toRule.out wa))
  have zb := (Finset.mem_filter.mp (show z ∈ nbr G B r by rw [only]; simp)).1
  let C := blocks G A B x w
  have bound : 2 ≤ C.card :=
    S.blockTwice x w z xa wa zb (Finset.mem_sdiff.mp xp).2 (Finset.mem_sdiff.mp wp).2
      ne miss (pos x rx) (pos w rw') (S.lightAttachment r rl z only x xu rx)
      (S.lightAttachment r rl z only w wu rw') xe we
  have out : f ∉ C := by
    intro h
    have d : degreeOn G A f = 3 := (Finset.mem_filter.mp h).2.1
    rw [F.fA] at d
    omega
  have sub : insert f C ⊆ actualHigh G :=
    Finset.insert_subset (S.bHigh F.fb) (fun _ h => S.bHigh (Finset.mem_filter.mp h).1)
  have cap := S.cap _ 2 sub (by
    intro y hy
    rcases Finset.mem_insert.mp hy with e | h
    · subst y; exact F.fLow
    · exact F.leafBlocker r rl z only big x w xu wu rx rw' ne y h)
  rw [Finset.card_insert_of_notMem out] at cap
  omega

end Blue
#print axioms Solo.lightAttachment
#print axioms Blue.leafBlocker
#print axioms Blue.oneLeaf
end Formal384b.Anchored
