module

public import HAnchorFlipDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem stalledNeighbors (x : Fin n) (xl : x ∈ S.L)
    (stuck : ∀ y ∈ A \ {p,q}, G.adj x y ≠ true)
    (z : Fin n) (zb : z ∈ B) (xz : G.adj x z = true) :
    nbr G (actualHigh G) x ⊆ insert z (({p,q} : Nodes n).erase x) := by
  intro y hy
  obtain ⟨yh,xy⟩ := Finset.mem_filter.mp hy
  rw [← S.cut.cover] at yh
  rcases Finset.mem_union.mp yh with ya | yb
  · apply Finset.mem_insert.mpr
    right
    refine Finset.mem_erase.mpr ⟨(edgeNe G xy).symm,?_⟩
    by_contra off
    exact stuck y (Finset.mem_sdiff.mpr ⟨ya,off⟩) xy
  · have mem : y ∈ nbr G B x := Finset.mem_filter.mpr ⟨yb,xy⟩
    rw [S.lightOnly x xl z zb xz,Finset.mem_singleton] at mem
    exact Finset.mem_insert.mpr (Or.inl mem)

theorem stalledRank (two : S.L.card = 2) :
    ∃ x ∈ S.L, G.trianglesAt x = 2 := by
  obtain ⟨x,xl,stuck⟩ := S.stalled two
  have xp : x ∈ ({p,q} : Nodes n) := (Finset.mem_filter.mp xl).1
  obtain ⟨z,zb,xz⟩ := S.cut.red x xp
  refine ⟨x,xl,rankTwo S.C S.two (by rw [S.pair]; exact xp) ?_⟩
  have small := Finset.card_le_card (S.stalledNeighbors x xl stuck z zb xz)
  have le := Finset.card_insert_le z (({p,q} : Nodes n).erase x)
  rw [Finset.card_erase_of_mem xp,show ({p,q} : Nodes n).card = 2 by simp [S.ne]] at le
  change (nbr G (actualHigh G) x).card ≤ 2
  omega

theorem shared (two : S.L.card = 2) :
    ∃ z ∈ B, ∀ y ∈ ({p,q} : Nodes n), nbr G B y = {z} := by
  obtain ⟨x,xl,stuck⟩ := S.stalled two
  have xp : x ∈ ({p,q} : Nodes n) := (Finset.mem_filter.mp xl).1
  obtain ⟨z,zb,xz⟩ := S.cut.red x xp
  obtain ⟨w,xw,zw⟩ := S.C.paid x z xz
  have wh : w ∈ actualHigh G := S.highOnly (S.bHigh zb) (S.bOff zb) w zw
  have wn : w ∈ nbr G (actualHigh G) x := Finset.mem_filter.mpr ⟨wh,xw⟩
  have ws := S.stalledNeighbors x xl stuck z zb xz wn
  have wp := (Finset.mem_erase.mp ((Finset.mem_insert.mp ws).resolve_left
    (edgeNe G zw).symm)).2
  have eq : S.L = {p,q} := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (show ({p,q} : Nodes n).card ≤ S.L.card by rw [two]; simp [S.ne])
  have pair : ({x,w} : Nodes n) = {p,q} :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset xp (Finset.singleton_subset_iff.mpr wp)) (by simp [S.ne,edgeNe G xw])
  refine ⟨z,zb,?_⟩
  intro y yp
  apply S.lightOnly y (by rw [eq]; exact yp) z zb
  rw [← pair] at yp
  rcases Finset.mem_insert.mp yp with e | h
  · subst y; exact xz
  · rw [Finset.mem_singleton.mp h]
    exact (G.symm _ _).trans zw

theorem singleAnchor (two : S.L.card = 2) : S.X.card ≤ 1 := by
  obtain ⟨z,_,same⟩ := S.shared two
  have sub : S.X ⊆ {z} := by
    intro w wx
    obtain ⟨_,x,xp,eq⟩ := (anchorIff _ _ _ _).mp wx
    exact Finset.mem_singleton.mpr (Finset.singleton_injective (eq.symm.trans (same x xp)))
  exact (Finset.card_le_card sub).trans (Finset.card_singleton _).le

theorem sharedTight (two : S.L.card = 2) (z : Fin n) (zx : z ∈ S.X) (zt : z ∈ S.T) :
    nbr G A z = {p,q} := by
  obtain ⟨w,_,same⟩ := S.shared two
  obtain ⟨_,x,xp,eq⟩ := (anchorIff _ _ _ _).mp zx
  have zw := Finset.singleton_injective (eq.symm.trans (same x xp))
  subst w
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y yp
    have hit : z ∈ nbr G B y := by rw [same y yp]; simp
    exact Finset.mem_filter.mpr ⟨S.cut.left yp,(G.symm _ _).trans (Finset.mem_filter.mp hit).2⟩
  · rw [show (nbr G A z).card = 2 from (Finset.mem_filter.mp zt).2]
    simp [S.ne]

theorem noExposure (stable : S.T ⊆ S.X) (two : S.L.card = 2) : S.E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x xe
  obtain ⟨xp,z,zt,zx⟩ := Finset.mem_filter.mp xe
  have hit : x ∈ nbr G A z := Finset.mem_filter.mpr ⟨S.ea xe,zx⟩
  rw [S.sharedTight two z (stable zt) zt] at hit
  exact (Finset.mem_sdiff.mp xp).2 hit

end Solo
#print axioms Solo.stalledRank
#print axioms Solo.shared
#print axioms Solo.singleAnchor
#print axioms Solo.noExposure
end Formal384b.Anchored
