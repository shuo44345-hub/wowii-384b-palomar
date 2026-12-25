module

public import HAnchorBlueCountDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}
namespace Blue
variable (F : Blue S f g)
include F

theorem reject : False := by
  have m6 := S.width
  by_cases intruder : ∃ v, F.frame.Intruder v
  · obtain ⟨v,hit⟩ := intruder
    apply S.pack (F.left ∪ F.R) (F.right.erase v)
      (Finset.union_subset F.leftA F.ra) ((Finset.erase_subset _ _).trans F.rightB) (2*m-3)
    · have vr : v ∈ F.right := Finset.mem_union.mpr (Or.inl hit.1)
      rw [Finset.card_union_of_disjoint F.apart,F.rSize,Finset.card_erase_of_mem vr]
      have size := F.count
      omega
    · intro x hx
      rcases Finset.mem_union.mp hx with xl | xr
      · exact F.leftWeak x xl
      · have le := F.frame.intruderLow hit x xr
        omega
    · exact F.rightWeak hit
    · omega
  by_cases gx : g ∈ S.X
  · apply S.pack F.left F.right F.leftA F.rightB (2*m-3) (F.bonus gx) F.leftWeak
    · intro z zr
      have le := F.rightStrong intruder z zr
      omega
    · omega
  · exact S.pack F.left F.right F.leftA F.rightB (2*m-4) F.count (F.leftStrong gx)
      (F.rightStrong intruder) (by omega)

end Blue

theorem Solo.singleB (S : Solo m G t p q A B)
    (zero : (flimsy G A B {p,q}).card = 0)
    (one : (flimsy G B A (anchors G {p,q} B)).card = 1) : False := by
  obtain ⟨f,g,F⟩ := S.blue zero one
  exact F.reject

#print axioms Blue.reject
#print axioms Solo.singleB
end Formal384b.Anchored
