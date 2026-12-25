module

public import HAnchorCrowdDec12
public import HAnchorLightDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem clearB (zero : (flimsy G A B {p,q}).card = 0) (stable : S.T ⊆ S.X)
    (z : Fin n) (zb : z ∈ B) (zx : z ∉ S.X) : G.trianglesAt z + S.T.card + 1 ≤ 2*m := by
  have width := S.width
  have et := S.e_le_t stable
  have tx := Finset.card_le_card stable
  have xl := S.x_le_l
  by_cases none : S.X.card = 0
  · have low := S.anchorlessRank zero stable none z zb zx
    omega
  have few : S.E.card ≤ S.L.card := by omega
  have bound := S.bBound zero few z zb zx
  by_contra large
  have pay := S.aSparse few
  have sz := Finset.card_sdiff_add_card_eq_card S.la
  rw [S.aSize] at sz
  have le := (S.b_pool z zb zx (S.quiet zero z zb zx)).bound
  have eq : G.trianglesAt z = edgeCount G (A \ S.L) + (A \ S.L).card := by omega
  obtain ⟨w,wx,wt⟩ := S.mateAnchor zero z zb zx eq
  have count := Finset.card_le_card (Finset.insert_subset wx stable)
  rw [Finset.card_insert_of_notMem wt] at count
  omega

theorem pack (Y Z : Nodes n) (ya : Y ⊆ A) (zb : Z ⊆ B) (k : Nat)
    (count : k ≤ Y.card + Z.card)
    (lowA : ∀ y ∈ Y, G.trianglesAt y ≤ k)
    (lowB : ∀ z ∈ Z, G.trianglesAt z ≤ k) (pos : 1 ≤ k) : False := by
  have sub : Y ∪ Z ⊆ actualHigh G := by
    rw [← S.cut.cover]
    exact Finset.union_subset_union ya zb
  have cap := S.cap _ (k-1) sub (by
    intro x h
    rcases Finset.mem_union.mp h with y | z
    · have le := lowA x y
      omega
    · have le := lowB x z
      omega)
  rw [Finset.card_union_of_disjoint (S.cut.apart.mono ya zb)] at cap
  omega

def unexposed : Nodes n := (A \ {p,q}) \ S.E

theorem unexposedA : S.unexposed ⊆ A := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1

theorem unexposedCount : S.unexposed.card + S.E.card + 1 = m := by
  have ps : ({p,q} : Nodes n) ⊆ A := S.cut.left
  have u : S.unexposed.card + S.E.card = (A \ {p,q}).card :=
    Finset.card_sdiff_add_card_eq_card S.ep
  have l := Finset.card_sdiff_add_card_eq_card ps
  rw [S.aSize,show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at l
  omega

theorem unexposedLow (zero : (flimsy G A B {p,q}).card = 0)
    (small : S.T.card ≤ 4) (x : Fin n) (xu : x ∈ S.unexposed) :
    G.trianglesAt x + 2*S.T.card + 1 ≤ 2*m := by
  obtain ⟨xp,xe⟩ := Finset.mem_sdiff.mp xu
  exact S.aBound zero small x (S.unexposedA xu) (Finset.mem_sdiff.mp xp).2 xe

theorem noClear (zero : (flimsy G A B {p,q}).card = 0)
    (other : (flimsy G B A (anchors G {p,q} B)).card = 0) : False := by
  have tx := S.stable other
  have et := S.e_le_t tx
  have xl := S.x_le_l
  have t2 := (Finset.card_le_card tx).trans (xl.trans S.lSize)
  have width := S.width
  have apart : Disjoint S.unexposed S.L := by
    apply Finset.disjoint_left.mpr
    intro x xu xl'
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp xu).1).2 (Finset.mem_filter.mp xl').1
  apply S.pack (S.unexposed ∪ S.L) (B \ S.X) (Finset.union_subset S.unexposedA S.la)
    Finset.sdiff_subset (2*m-1-S.T.card)
  · rw [Finset.card_union_of_disjoint apart]
    have a := S.unexposedCount
    have b := Finset.card_sdiff_add_card_eq_card S.xb
    rw [S.bSize] at b
    omega
  · intro x h
    rcases Finset.mem_union.mp h with xu | xp
    · have le := S.unexposedLow zero (by omega) x xu
      omega
    · have le := S.lightRank tx x xp
      omega
  · intro z h
    obtain ⟨zb,zx⟩ := Finset.mem_sdiff.mp h
    have le := S.clearB zero tx z zb zx
    omega
  · omega

end Solo
#print axioms Solo.clearB
#print axioms Solo.pack
#print axioms Solo.noClear
end Formal384b.Anchored
