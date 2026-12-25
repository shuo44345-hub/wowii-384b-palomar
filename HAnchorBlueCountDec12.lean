module

public import HAnchorBlueLeavesDec12
public import HAnchorBlueLightDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}

namespace Blue
variable (F : Blue S f g)

def left (_ : Blue S f g) : Nodes n := S.unexposed ∪ S.L
noncomputable def right : Nodes n := F.V ∪ F.K

include F

theorem leftA : F.left ⊆ A := Finset.union_subset S.unexposedA S.la
theorem rightB : F.right ⊆ B := Finset.union_subset F.vb (F.kt.trans S.tb)

theorem leftCount : F.left.card = S.unexposed.card + S.L.card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x xu xl
  exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp xu).1).2 (Finset.mem_filter.mp xl).1

theorem rightCount : F.right.card = F.V.card + F.K.card := by
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr (fun _ xv xk => F.vx xv (F.kx xk))

theorem count : 2*m-4 ≤ F.left.card + F.right.card := by
  have fromA := S.unexposedCount
  have fromB := Finset.card_sdiff_add_card_eq_card S.xb
  rw [S.bSize] at fromB
  have erase : (B \ S.X).card ≤ F.V.card + 1 := by
    by_cases gs : g ∈ B \ S.X
    · have h := Finset.card_erase_of_mem gs
      unfold V
      omega
    · unfold V
      rw [Finset.erase_eq_of_notMem gs]
      omega
  have pay := F.exposed
  have xl := F.width
  rw [F.leftCount,F.rightCount]
  omega

theorem bonus (gx : g ∈ S.X) : 2*m-3 ≤ F.left.card + F.right.card := by
  have fromA := S.unexposedCount
  have fromB := Finset.card_sdiff_add_card_eq_card S.xb
  rw [S.bSize] at fromB
  have same : F.V = B \ S.X :=
    Finset.erase_eq_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 gx)
  have pay := F.exposed
  have xl := F.width
  rw [F.leftCount,F.rightCount,same]
  omega

theorem apart : Disjoint F.left F.R := by
  apply Finset.disjoint_left.mpr
  intro x xl xr
  rcases Finset.mem_union.mp xl with xu | light
  · exact F.rOutside x xr xu
  · exact (Finset.mem_sdiff.mp (F.rl xr)).2 light

theorem leftWeak (x : Fin n) (xl : x ∈ F.left) : G.trianglesAt x ≤ 2*m-3 := by
  rcases Finset.mem_union.mp xl with xu | pin
  · exact F.baseA x xu
  · have rank := F.lightEight x pin
    have m6 := S.width
    omega

theorem leftStrong (gx : g ∉ S.X) (x : Fin n) (xl : x ∈ F.left) :
    G.trianglesAt x ≤ 2*m-4 := by
  rcases Finset.mem_union.mp xl with xu | pin
  · exact F.improvedA gx x xu
  · have rank := F.lightEight x pin
    have m6 := S.width
    omega

theorem rightStrong (no : ¬ ∃ v, F.frame.Intruder v) (z : Fin n) (zr : z ∈ F.right) :
    G.trianglesAt z ≤ 2*m-4 := by
  rcases Finset.mem_union.mp zr with zv | zk
  · exact F.strongLeaf no z zv
  · have rank := F.tightLow z zk
    have m6 := S.width
    omega

theorem rightWeak {v} (hit : F.frame.Intruder v) (z : Fin n) (zr : z ∈ F.right.erase v) :
    G.trianglesAt z ≤ 2*m-3 := by
  obtain ⟨ne,h⟩ := Finset.mem_erase.mp zr
  rcases Finset.mem_union.mp h with zv | zk
  · apply F.weakLeaf z zv
    intro h'
    obtain ⟨x,xr,xz⟩ := h'.2.2.2
    exact ne (F.frame.only hit zv h'.2.1 x xr xz)
  · have rank := F.tightLow z zk
    have m6 := S.width
    omega

end Blue
#print axioms Blue.count
#print axioms Blue.bonus
#print axioms Blue.leftStrong
#print axioms Blue.rightWeak
end Formal384b.Anchored
