module

public import HAnchorTwoDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11Strict
variable {n m : Nat} {G : Graph n} {P Q A B L M : Nodes n} {t p q : Fin n}

noncomputable def anchors (G : Graph n) (P B : Nodes n) : Nodes n := by
  classical
  exact B.filter (fun y => ∃ x ∈ P, nbr G B x = {y})

def flimsy (G : Graph n) (A B R : Nodes n) :=
  (A \ R).filter (fun x => degreeOn G B x = 2)

theorem anchorIff (G : Graph n) (P B : Nodes n) (x : Fin n) :
    x ∈ anchors G P B ↔ x ∈ B ∧ ∃ y ∈ P, nbr G B y = {x} := by
  classical
  simp only [anchors,Finset.mem_filter]

/-- One actual tip t, the two roots p and q pinned to side A, and the
canonical maximum cut. Other low vertices, if any, are isolated. -/
structure Solo (m : Nat) (G : Graph n) (t p q : Fin n) (A B : Nodes n) : Prop where
  C : Core G
  fail : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2
  two : G.degree t = 2
  only : ∀ v, G.degree v = 2 → v = t
  pair : contacts G t = {p,q}
  ne : p ≠ q
  width : 6 ≤ m
  h : G.highCount = 2*m+1
  cut : Opt G {p,q} ∅ A B

theorem makeSolo (C : Core G) (fail : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (dt : G.degree t = 2) (only : ∀ v, G.degree v = 2 → v = t) :
    ∃ m p q A B, Solo m G t p q A B := by
  let P := contacts G t
  have high := rootsHigh C dt
  have seed : Rule G P ∅ P (actualHigh G \ P) := by
    refine ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset high,
      Finset.Subset.refl _,Finset.empty_subset _,?_,by simp⟩
    intro i hi
    obtain ⟨j,hj⟩ := hasOption C dt hi
    obtain ⟨hit,out⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨jh,ij⟩ := Finset.mem_filter.mp hit
    exact ⟨j,Finset.mem_sdiff.mpr ⟨jh,out⟩,ij⟩
  obtain ⟨A,B,F⟩ := seed.optimize
  obtain ⟨p,q,ne,pair⟩ := Finset.card_eq_two.mp (pairSize G t dt)
  have tight := C.tight
  have odd := C.odd
  have large := C.large
  refine ⟨G.highCount/2,p,q,A,B,C,fail,dt,only,pair,ne,by omega,by omega,?_⟩
  rw [← pair]
  exact F

namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem pads : Pads G {p,q} {t} := by rw [← S.pair]; exact padOne G t S.two

theorem pa : p ∈ A := S.cut.left (by simp)
theorem qa : q ∈ A := S.cut.left (by simp)

theorem sizes : A.card = m+1 ∧ B.card = m := by
  obtain ⟨_,_,_,al⟩ := S.cut.omissions S.C S.pads (padEmpty G)
  obtain ⟨_,_,_,bl⟩ := S.cut.swap.omissions S.C (padEmpty G) S.pads
  rw [Finset.card_empty] at al
  rw [Finset.card_singleton] at bl
  have h := S.h
  have total := S.cut.exactSize
  have qh := S.C.tight
  have bad := S.fail
  omega

theorem aSize : A.card = m+1 := S.sizes.1
theorem bSize : B.card = m := S.sizes.2

theorem reverse : Solo m G t q p A B := by
  have eq : ({p,q} : Nodes n) = {q,p} := by ext x; simp [or_comm]
  exact ⟨S.C,S.fail,S.two,S.only,S.pair.trans eq,S.ne.symm,S.width,S.h,by rw [←eq]; exact S.cut⟩

theorem movableA {x : Fin n} (out : x ∉ ({p,q} : Nodes n)) : Movable G {p,q} ∅ A x :=
  ⟨out,by simp⟩

theorem movableB {x : Fin n} (xb : x ∈ B) (out : x ∉ anchors G {p,q} B) :
    Movable G ∅ {p,q} B x := by
  refine ⟨Finset.notMem_empty _,?_⟩
  intro y yp
  by_contra fail
  obtain ⟨w,wb,yw⟩ := S.cut.red y yp
  have only (z : Fin n) (zb : z ∈ B) (yz : G.adj y z = true) : z = x := by
    by_contra ne
    exact fail ⟨z,zb,ne,yz⟩
  apply out
  refine (anchorIff _ _ _ _).mpr ⟨xb,y,yp,?_⟩
  ext z
  rw [Finset.mem_singleton]
  constructor
  · intro h
    exact only z (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  · intro e
    have zw := e.trans (only w wb yw).symm
    rw [zw]
    exact Finset.mem_filter.mpr ⟨wb,yw⟩

theorem strictA (x : Fin n) (xa : x ∈ A) (out : x ∉ ({p,q} : Nodes n)) :
    degreeOn G A x < degreeOn G B x := by
  have free := S.movableA out
  have le := S.cut.balance x xa free
  by_contra bad
  have fixed := S.cut.tied x xa free (by omega)
  have T : Solo m G t p q (A.erase x) (insert x B) :=
    ⟨S.C,S.fail,S.two,S.only,S.pair,S.ne,S.width,S.h,fixed⟩
  have sz := T.bSize
  rw [Finset.card_insert_of_notMem (S.cut.toRule.out xa),S.bSize] at sz
  omega

theorem strictB (x : Fin n) (xb : x ∈ B) (out : x ∉ anchors G {p,q} B) :
    degreeOn G B x < degreeOn G A x := by
  have free := S.movableB xb out
  have le := S.cut.swap.balance x xb free
  by_contra bad
  have fixed := S.cut.swap.tied x xb free (by omega)
  have T : Solo m G t p q (insert x A) (B.erase x) :=
    ⟨S.C,S.fail,S.two,S.only,S.pair,S.ne,S.width,S.h,fixed.swap⟩
  have sz := T.aSize
  rw [Finset.card_insert_of_notMem (S.cut.toRule.swap.out xb),S.aSize] at sz
  omega

end Solo
#print axioms makeSolo
#print axioms Solo.sizes
#print axioms Solo.strictA
#print axioms Solo.strictB
end Formal384b.Anchored
