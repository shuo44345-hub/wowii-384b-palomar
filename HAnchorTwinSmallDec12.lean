module

public import HAnchorTwinSwapDec12
public import HAnchorTwinMateDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

theorem smallIso (six : m = 6) (x0 : S.X.card = 0) (w : Fin n) (ww : w ∈ F.W)
    (iso : degreeOn G B w = 0)
    (miss : (∀ x ∈ F.left.R, G.adj x w ≠ true) ∨ (∀ x ∈ F.right.R, G.adj x w ≠ true))
    (hi : 2*m-6 < G.trianglesAt w) :
    G.trianglesAt v ≤ 2*m-6 ∧
    (∀ x∈F.right.R, ∀ y∈F.right.R, x ≠ y → G.adj x y = true) ∧
    (∀ w' ∈ F.W, w' ≠ w → degreeOn G B w' = 0 →
      ((∀ x ∈ F.left.R, G.adj x w' ≠ true) ∨ (∀ x ∈ F.right.R, G.adj x w' ≠ true)) →
      G.trianglesAt w' ≤ 2*m-6) := by
  obtain ⟨⟨i,ir,iv⟩,cap⟩ := F.richRight x0 ww iso miss (by omega)
  obtain ⟨low,cl⟩ := F.lowMate x0 i ir iv
  refine ⟨low,cl,?_⟩
  intro y yw ne iso' miss'
  by_contra bad
  have bound := (F.richRight x0 yw iso' miss' (by omega)).2
  exact ne (S.C.unique (S.bHigh (F.wB yw)) (S.bHigh (F.wB ww)) (by omega))

end BlueDuo
#print axioms BlueDuo.smallIso
end Formal384b.Anchored
