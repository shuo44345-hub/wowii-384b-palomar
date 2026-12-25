module

public import HAnchorBlueThirdDec12
public import HAnchorBlueRanksDec12
public import HEvenSameCoreDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}

structure BlueDuo (S : Solo m G t p q A B) (a c u v : Fin n) : Prop where
  left : BFrame S a u
  right : BFrame S c v
  ac : a ≠ c
  top : G.trianglesAt a = 3
  bot : G.trianglesAt c = 2

theorem Solo.blueDuo (S : Solo m G t p q A B)
    (two : (flimsy G B A (anchors G {p,q} B)).card = 2) :
    ∃ a c u v, BlueDuo S a c u v := by
  have zero : (flimsy G A B {p,q}).card = 0 := by have := S.few; omega
  obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp two
  have fx : x ∈ flimsy G B A (anchors G {p,q} B) := by rw [pair];simp
  have fy : y ∈ flimsy G B A (anchors G {p,q} B) := by rw [pair];simp
  have dx : (nbr G B x).card = 1 := (S.rankB x fx).1
  have dy : (nbr G B y).card = 1 := (S.rankB y fy).1
  obtain ⟨u,xu⟩ := Finset.card_eq_one.mp dx
  obtain ⟨v,yv⟩ := Finset.card_eq_one.mp dy
  have C : BFrame S x u := ⟨zero,fx,xu⟩
  have D : BFrame S y v := ⟨zero,fy,yv⟩
  have diff : G.trianglesAt x ≠ G.trianglesAt y :=
    fun e => xy (S.C.unique (S.bHigh C.fb) (S.bHigh D.fb) e)
  have bx := S.C.floor x (S.bHigh C.fb)
  have by' := S.C.floor y (S.bHigh D.fb)
  have ux := C.fLow
  have uy := D.fLow
  by_cases top : G.trianglesAt x = 3
  · exact ⟨x,y,u,v,C,D,xy,top,by omega⟩
  exact ⟨y,x,v,u,D,C,xy.symm,by omega,by omega⟩

namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

theorem noAC : G.adj a c ≠ true := by
  intro edge
  have h := fullLower G a c edge (by rw [(S.rankB a F.left.ff).2.2.1,F.top])
  rw [F.top,F.bot] at h
  omega

theorem cu : c ≠ u := by intro e;subst u;exact F.noAC F.left.fg
theorem av : a ≠ v := by intro e;subst v;exact F.noAC ((G.symm _ _).trans F.right.fg)

theorem clique {x y} (hx : x ∈ F.left.R) (hy : y ∈ F.left.R) (ne : x ≠ y) :
    G.adj x y = true := by
  have cl := fullLink G Finset.univ a (Finset.mem_univ _)
    (fun _ _ _ _ _ => Finset.mem_univ _) (by
      rw [degreeAll,(S.rankB a F.left.ff).2.2.1,F.top])
  exact cl x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩)
    y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩) ne

theorem noIntruder {w : Fin n} (hit : F.left.Intruder w) : False := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < F.left.R.card by rw [F.left.rSize];decide)
  obtain ⟨y,hy,ne⟩ := F.left.other x hx
  exact (F.left.exposed hit x hx).2.1 y hy (F.clique hx hy ne.symm)

theorem dis : Disjoint F.left.R F.right.R := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact F.noIntruder (w:=c) ⟨Finset.mem_erase.mpr ⟨F.cu,Finset.mem_sdiff.mpr
    ⟨F.right.fb,F.right.fx⟩⟩,F.ac.symm,F.right.fB.ge,x,hx,F.right.seen hy⟩

theorem otherLow {x : Fin n} (xh : x ∈ actualHigh G) (xa : x ≠ a) (xc : x ≠ c) :
    4 ≤ G.trianglesAt x := by
  have y := S.C.floor x xh
  have top : G.trianglesAt x ≠ 3 := fun eq => xa (S.C.unique xh (S.bHigh F.left.fb)
    (eq.trans F.top.symm))
  have low : G.trianglesAt x ≠ 2 := fun eq => xc (S.C.unique xh (S.bHigh F.right.fb)
    (eq.trans F.bot.symm))
  omega

theorem lOne : S.L.card ≤ 1 := by
  have le := S.lSize
  by_contra no
  obtain ⟨x,xl,eq⟩ := S.stalledRank (by omega)
  have o := S.cut.toRule.out (S.la xl)
  have bound := F.otherLow (S.aHigh (S.la xl)) (fun h => o (h.symm ▸ F.left.fb))
    (fun h => o (h.symm ▸ F.right.fb))
  omega

theorem tight {z : Fin n} (zt : z ∈ S.T) (za : z ≠ a) (zc : z ≠ c) : z ∈ S.X := by
  by_contra no
  have h : z ∈ flimsy G B A (anchors G {p,q} B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨S.tb zt,no⟩,(Finset.mem_filter.mp zt).2⟩
  have hi := F.otherLow (S.bHigh (S.tb zt)) za zc
  have lo := (S.rankB z h).2.2.2
  omega

end BlueDuo
#print axioms Solo.blueDuo
#print axioms BlueDuo.dis
#print axioms BlueDuo.lOne
end Formal384b.Anchored
