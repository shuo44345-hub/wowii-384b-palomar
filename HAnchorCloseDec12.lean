module

public import HAnchorMixedFinalDec12
public import HAnchorTwinFinalReviewDec12
public import HSmallClosedDec12
public import Q13CompleteDec12

@[expose] public section

/-! From the anchored cut back to the original connected graph.
There is no finite upper cutoff, random sampling, or order normalization
in this route. In particular, the graph passed to the core theorem may
have isolated vertices, and need not be connected. -/
namespace Formal384b.Anchored
open EarMatching
variable {n m : Nat} {G : Graph n} {A B : H11Strict.Nodes n} {t p q : Fin n}

theorem noSolo (S : Solo m G t p q A B) : False :=
  S.doubleB S.onlyB

theorem solvedCore (G : Graph n) (C : EarMatching.Core G) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  apply reduceOne G C
  intro t dt only
  by_contra fail
  obtain ⟨_,_,_,_,_,S⟩ := makeSolo C fail dt only
  exact noSolo S

theorem fromFifteen (G : Graph n) (con : Connected G) (lo : 15 ≤ triangleValueCount G) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 :=
  EarMatching.reduce G con lo (fun J _ C => solvedCore J C)

theorem fromTwelve (G : Graph n) (con : Connected G) (lo : 12 ≤ triangleValueCount G) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  by_cases hi : triangleValueCount G ≤ 14
  · exact Q13Complete.interval G con lo hi
  exact fromFifteen G con (by omega)

theorem originalExceptEleven (G : Graph n) (ord : 2 < n) (con : Connected G)
    (not11 : triangleValueCount G ≠ 11) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  by_cases small : triangleValueCount G ≤ 10
  · exact SmallSpectrum.through_ten G ord con small
  exact fromTwelve G con (by omega)

#check fromFifteen
#check originalExceptEleven
#print axioms noSolo
#print axioms solvedCore
#print axioms fromFifteen
#print axioms fromTwelve
#print axioms originalExceptEleven
end Formal384b.Anchored
