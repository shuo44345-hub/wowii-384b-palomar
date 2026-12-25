module

public import HAnySharedPairDec12
public import HEvenNativeDec12
public import HAnyEarReduceDec12

@[expose] public section

namespace Formal384b.EarMatching
open H11SinglePendant H11Carry H11Rank
open H11Reserve (triangleDegree lowTriangle)
open H11Strict.Even (nativeEven nativeOddLowChain)
open FreeEar (Paid)

variable {n : Nat} {G : Graph n}

/-- A purely graph-theoretic residual case. Every nonisolated low
vertex is a triangle tip and the root pairs of the tips form a matching.
The template has no premise concerning the target or any smaller graph. -/
structure Core (G : Graph n) : Prop where
  large : 15 ≤ triangleValueCount G
  odd : triangleValueCount G % 2 = 1
  tight : triangleValueCount G = G.highCount+2
  paid : Paid G
  unique : Set.InjOn G.trianglesAt (↑(actualHigh G) : Set (Fin n))
  floor : ∀ x ∈ actualHigh G, 2 ≤ G.trianglesAt x
  tip : ∀ t, G.degree t = 2 → Tip G t
  has : ∃ t, G.degree t = 2
  matching : ∀ a b s, G.degree a = 2 → G.degree b = 2 →
    G.adj a s = true → G.adj b s = true → a = b

theorem coreOfFailure (G : Graph n) (large : 15 ≤ triangleValueCount G)
    (tight : triangleValueCount G = G.highCount+2) (paid : Paid G)
    (fail : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) : Core G := by
  have odd : triangleValueCount G % 2 = 1 := by
    by_contra no
    obtain ⟨_,_,_,gm⟩ := nativeEven G (by omega) (by omega)
    exact fail gm
  have big (a b : Fin n) (da : G.degree a = 2) (ab : G.adj a b = true) :
      3 ≤ G.degree b := by
    by_contra low
    obtain ⟨_,_,_,gm⟩ := nativeOddLowChain G (by omega) odd a b da ab (by omega)
    exact fail gm
  have tip (t : Fin n) (d : G.degree t = 2) : Tip G t := by
    obtain ⟨x,_,_,tx,_⟩ := two_vertices_of_cardinal (G.adj t) d.ge
    obtain ⟨y,ty,xy⟩ := paid t x tx
    exact ⟨x,y,d,big t x d tx,big t y d ty,tx,ty,xy⟩
  obtain ⟨inj,rich⟩ := separation G (actualHigh G) (by rw [actualHighCard]; omega) (by
    intro y hy
    rw [memHigh] at hy
    omega)
  obtain ⟨t,_,_,d,_⟩ := lowTriangle G (by omega)
  refine ⟨large,odd,tight,paid,inj,rich,tip,⟨t,d⟩,?_⟩
  intro a b s da db as' bs
  by_contra ne
  have apart : G.adj a b = false := by
    cases e : G.adj a b with
    | false => rfl
    | true => have h := big a b da e; omega
  exact fail (shared G large a b s da db ne apart as' bs).2

theorem Core.low (C : Core G) (t : Fin n) (d : G.degree t ≤ 2) :
    (∀ x, G.adj t x ≠ true) ∨ Tip G t := by
  by_cases two : G.degree t = 2
  · exact Or.inr (C.tip t two)
  left
  intro x tx
  obtain ⟨y,ty,xy⟩ := C.paid t x tx
  have h := triangleDegree G x t y ((G.symm _ _).trans tx) xy ty
  omega

theorem reduce (G : Graph n) (con : Connected G) (large : 15 ≤ triangleValueCount G)
    (residual : ∀ J : Graph n, triangleValueCount J = triangleValueCount G → Core J →
      gammaTwo J ≤ n - (triangleValueCount J+1)/2) :
    gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  apply FreeEar.reduce G con (by omega)
  intro J same tight paid
  by_contra fail
  exact fail (residual J same (coreOfFailure J (by omega) tight paid fail))

#print axioms coreOfFailure
#print axioms Core.low
#print axioms reduce
end Formal384b.EarMatching
