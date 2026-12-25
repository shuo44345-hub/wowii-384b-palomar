module

public import HAnchorMixedLargeDec12
public import HAnchorMixedMateSixDec12
public import HAnchorMixedRootsSixDec12
public import HAnchorDoubleFinal

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

include D

theorem reject : False := by
  by_cases small : m = 6
  · exact D.finish (fun _ h => D.lightRankSix small h) (fun _ h => D.tightRankSix small h)
      (D.mateSix small)
  have width := D.width
  exact D.large (by omega)

end Frame
end Formal384b.Anchored.Mixed

namespace Formal384b.Anchored
open H11Strict H11Rank
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

theorem Solo.mixed (S : Solo m G t p q A B)
    (one : (flimsy G A B {p,q}).card = 1)
    (other : (flimsy G B A (anchors G {p,q} B)).card = 1) : False := by
  obtain ⟨x,u,y,z,D⟩ := Mixed.construct S one other
  exact D.reject

theorem Solo.onlyB (S : Solo m G t p q A B) :
    (flimsy G B A (anchors G {p,q} B)).card = 2 := by
  have total := S.exactlyTwo
  have no2 : (flimsy G A B {p,q}).card ≠ 2 := S.doubleA
  have no1 : (flimsy G A B {p,q}).card ≠ 1 := fun h => S.mixed h (by omega)
  omega

#print axioms Mixed.Frame.reject
#print axioms Solo.mixed
#print axioms Solo.onlyB
end Formal384b.Anchored
