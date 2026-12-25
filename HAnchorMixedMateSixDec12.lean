module

public import HAnchorMixedMateRestrictV2Dec12
public import HAnchorMixedMateTightDec12

@[expose] public section

/-! The last mixed mate bound at the minimum width. -/

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem mateSix (small : m = 6) (zv : z ∈ D.V) : G.trianglesAt z ≤ D.M := by
  by_cases all : D.toSolo.X ⊆ D.toSolo.T
  · obtain ⟨uu,hit⟩ := D.mateRestrict small zv all
    exact D.mateTightSix small zv uu all hit
  have cap := (edgeMono G (D.npSub zv)).trans (D.looseBudget all)
  have pay := D.matePay zv
  unfold M
  omega

#check mateSix
#print axioms mateSix

end Frame
end Formal384b.Anchored.Mixed
