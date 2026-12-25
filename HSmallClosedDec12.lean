module

public import HSmallModelDec12
public import HSmallReceiptDec12

@[expose] public section
/-! The bound on the original graph. No order, connectivity or
density restrictions have been introduced beyond those in #384b. -/
namespace Formal384b.SmallSpectrum
open FreeEar (Paid reduce even_original)
open OddBonus (close)
open OddTest (one three five seven)
variable {n : Nat}

theorem tight_odd (G : Graph n) (tight : triangleValueCount G = G.highCount + 2)
    (paid : Paid G) (odd : G.highCount % 2 = 1) (small : G.highCount ≤ 7) :
    gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  rcases (show G.highCount = 1 ∨ G.highCount = 3 ∨ G.highCount = 5 ∨
      G.highCount = 7 by omega) with h|h|h|h
  · exact close one.1 one.2 G h (by decide) tight paid
  · exact close three.1 three.2 G h (by decide) tight paid
  · exact close five.1 five.2 G h (by decide) tight paid
  exact close seven.1 seven.2 G h (by decide) tight paid

theorem through_ten (G : Graph n) (ord : 2 < n) (con : Connected G)
    (small : triangleValueCount G ≤ 10) :
    gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  by_cases tiny : triangleValueCount G ≤ 2
  · exact HubPath.tiny G ord con tiny
  by_cases even : triangleValueCount G % 2 = 0
  · exact even_original G con (by omega) even
  apply reduce G con (by omega)
  intro J same tight paid
  exact tight_odd J tight paid (by omega) (by omega)

theorem residue (G : Graph n) (ord : 2 < n) (con : Connected G)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) :
    11 ≤ triangleValueCount G ∧ triangleValueCount G % 2 = 1 := by
  have big : ¬ triangleValueCount G ≤ 10 := fun h => bad (through_ten G ord con h)
  have odd : ¬ triangleValueCount G % 2 = 0 :=
    fun h => bad (even_original G con (by omega) h)
  omega

#print axioms tight_odd
#print axioms through_ten
#print axioms residue
end Formal384b.SmallSpectrum
