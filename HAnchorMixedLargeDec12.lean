module

public import HAnchorMixedLinkDec12
public import HAnchorMixedCapDec12
public import HAnchorMixedRootsDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem finish
    (l : ∀ i ∈ D.toSolo.L, G.trianglesAt i ≤ D.M)
    (s : ∀ j ∈ D.toSolo.T ∩ D.toSolo.X, G.trianglesAt j ≤ D.M)
    (cost : z ∈ D.V → G.trianglesAt z ≤ D.M) : False := by
  refine D.capClose (fun _ h k => D.ordinaryA h k) ?_ l s
  intro j jv jo
  by_cases eq : j = z
  · subst j; exact cost jv
  exact D.actualB jv jo eq

theorem large (big : 7 ≤ m) : False :=
  D.finish (fun _ h => D.lightRank big h) (fun _ h => D.tightRank big h) (D.mateBig big)

end Frame
end Formal384b.Anchored.Mixed

namespace Formal384b.Anchored
open H11Strict H11Rank
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

theorem Solo.mixedLarge (S : Solo m G t p q A B) (big : 7 ≤ m)
    (one : (flimsy G A B {p,q}).card = 1)
    (other : (flimsy G B A (anchors G {p,q} B)).card = 1) : False := by
  obtain ⟨x,u,y,z,D⟩ := Mixed.construct S one other
  exact D.large big

#print axioms Mixed.Frame.finish
#print axioms Solo.mixedLarge
end Formal384b.Anchored
