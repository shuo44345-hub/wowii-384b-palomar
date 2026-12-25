module

public import HAnchorExactDec12
public import HAnchorMixedFrameDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem lightTripleLow (r : Fin n) (rl : r ∈ S.L) (z : Fin n)
    (only : nbr G B r = {z}) 
    (x w : Fin n) (xu : x ∈ S.unexposed) (wu : w ∈ S.unexposed)
    (rx : G.adj r x = true) (rw' : G.adj r w = true) (ne : x ≠ w)
    (y : Fin n) (hy : y ∈ blocks G A B x w) (yz : y ≠ z) (thin : Thin G A y) : G.trianglesAt y ≤ 3 := by
  obtain ⟨yb,three,yx,yw⟩ := Finset.mem_filter.mp hy
  have yr : G.adj y r ≠ true := by
    intro e
    have h : y ∈ nbr G B r := Finset.mem_filter.mpr ⟨yb,(G.symm _ _).trans e⟩
    rw [only,Finset.mem_singleton] at h
    exact yz h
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
    (thin.restrict (S := N) (fun b ba yb' => Finset.mem_filter.mpr ⟨ba,yb'⟩)).bound
  omega

end Solo

namespace Mixed.Frame
variable {x u y z : Fin n} (D : Frame m G t p q x u y z A B)
include D

theorem lightLeafMiss {r a : Fin n} (rl : r ∈ D.toSolo.L) (au : a ∈ D.U)
    (ax : a ≠ x) (regular : a ∉ D.IA) (ra : G.adj r a = true) :
    ∀ b ∈ D.K, G.adj b a ≠ true := by
  intro b bk ba
  have rA := D.toSolo.la rl
  have rx : r ≠ x := by
    intro e; subst r; exact D.xOut (Finset.mem_filter.mp rl).1
  have ne : a ≠ u := by
    intro eq
    subst a
    exact rx (D.uThin au r x ((G.symm _ _).trans ra) ((G.symm _ _).trans D.xu)
      (D.cut.toRule.out rA) (D.cut.toRule.out D.xA))
  have active : 1 ≤ degreeOn G A a :=
    Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨rA,(G.symm _ _).trans ra⟩⟩
  exact regular (Finset.mem_filter.mpr ⟨au,ax,ne,active,b,bk,ba⟩)

theorem lightLeaves (r : Fin n) (rl : r ∈ D.toSolo.L) :
    ((((nbr G A r) ∩ D.U).erase x) \ D.IA).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha c hc
  obtain ⟨as',ao⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨cs,co⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨ax,an⟩ := Finset.mem_erase.mp as'
  obtain ⟨cx,cn⟩ := Finset.mem_erase.mp cs
  obtain ⟨ah,au⟩ := Finset.mem_inter.mp an
  obtain ⟨ch,cu⟩ := Finset.mem_inter.mp cn
  obtain ⟨aa,ra⟩ := Finset.mem_filter.mp ah
  obtain ⟨ca,rc⟩ := Finset.mem_filter.mp ch
  obtain ⟨ap,ae⟩ := Finset.mem_sdiff.mp au
  obtain ⟨cp,ce⟩ := Finset.mem_sdiff.mp cu
  by_contra ne
  obtain ⟨l,lb,rl'⟩ := D.cut.red r (Finset.mem_filter.mp rl).1
  have only := D.toSolo.lightOnly r rl l lb rl'
  have pos (v : Fin n) (rv : G.adj r v = true) : 1 ≤ degreeOn G A v :=
    Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨D.toSolo.la rl,(G.symm _ _).trans rv⟩⟩
  have miss : G.adj a c ≠ true := fun hit =>
    edgeNe G rc (D.uThin au r c ((G.symm _ _).trans ra) hit
      (D.cut.toRule.out (D.toSolo.la rl)) (D.cut.toRule.out ca))
  have double : 1 < (blocks G A B a c).card :=
    D.toSolo.blockTwice a c l aa ca lb (Finset.mem_sdiff.mp ap).2 (Finset.mem_sdiff.mp cp).2
      ne miss (pos a ra) (pos c rc) (D.toSolo.lightAttachment r rl l only a au ra)
      (D.toSolo.lightAttachment r rl l only c cu rc) ae ce
  obtain ⟨b,bh,bl⟩ : ∃ b ∈ blocks G A B a c, b ≠ l := by
    obtain ⟨v,hv,w,hw,vw⟩ := Finset.one_lt_card.mp double
    by_cases e : w = l
    · subst w; exact ⟨v,hv,vw⟩
    · exact ⟨w,hw,e⟩
  obtain ⟨bb,d,ba,_⟩ := Finset.mem_filter.mp bh
  have bx : b ∉ D.toSolo.X := fun h =>
    bl (Finset.card_le_one.mp D.toSolo.anchorBound b h l (D.toSolo.light rl lb rl'))
  have bv : b ∈ D.V := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨bb,bx⟩,
    fun bk => D.lightLeafMiss rl au ax ao ra b bk ba⟩
  have low := D.toSolo.lightTripleLow r rl l only a c au cu ra rc ne b bh bl (D.vThin bv)
  have high := D.toSolo.heavy b (D.toSolo.bHigh bb)
    (fun e => D.cut.toRule.swap.out bb (Finset.mem_sdiff.mp (Finset.mem_filter.mp e).1).1)
    (fun e => by have h := (Finset.mem_filter.mp e).2; omega)
  omega

end Mixed.Frame
#print axioms Solo.lightTripleLow
#print axioms Mixed.Frame.lightLeafMiss
#print axioms Mixed.Frame.lightLeaves
end Formal384b.Anchored
