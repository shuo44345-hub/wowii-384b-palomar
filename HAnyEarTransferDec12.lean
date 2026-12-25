module

public import HAnyEarReduceDec12
public import H11NineOriginalDec12
public import H11StrictNativeDec12

@[expose] public section

namespace Formal384b.EarTransfer
open Q13Nine (NineWideLaw)
open H11Strict (nativeTwelve nativeFourteen)
open FreeEar (reduce)
variable {n : Nat}

theorem twelve (G : Graph n) (con : Connected G) (q : triangleValueCount G = 12) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  apply reduce G con (by omega)
  intro J same tight _
  exact (nativeTwelve J (by omega) (by omega)).2

theorem thirteen_of_wide (law : NineWideLaw) (G : Graph n)
    (con : Connected G) (q : triangleValueCount G = 13) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  apply reduce G con (by omega)
  intro J same tight _
  exact (H11Carry.original law J (by omega) (by omega)).2

theorem fourteen (G : Graph n) (con : Connected G) (q : triangleValueCount G = 14) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  apply reduce G con (by omega)
  intro J same tight _
  exact (nativeFourteen J (by omega) (by omega)).2

#print axioms twelve
#print axioms thirteen_of_wide
#print axioms fourteen
end Formal384b.EarTransfer
