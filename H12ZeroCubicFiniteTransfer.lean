module

public import Formal384b.Definitions
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Formal384b.H12ZeroCubicFiniteTransferDec12

/-- The certified 11-site decision problem returns an actual five-set D,
    not a coloring. This native transfer uses its actual vertices in G.
    It does not assert that the external certificate is proved in Lean. -/
theorem sevenFromActualFive {n : Nat} (G : Graph n) (high D : Finset (Fin n))
    (s z : Fin n) (hs : s ∈ high) (twelve : high.card = 12) (hz : z ∉ high)
    (leafEdge : G.adj s z = true) (five : D.card = 5) (sub : D ⊆ high.erase s)
    (retainedHubNeighbor : ∃ t ∈ D, G.adj s t = true)
    (covered : ∀ x ∈ high.erase s, x ∉ D →
      ∃ v ∈ D, ∃ w ∈ D, v ≠ w ∧ G.adj x v = true ∧ G.adj x w = true) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  classical
  let A := high.erase s
  let M := A \ D
  let S := insert s M
  let mark : Finset (Fin n) → VertexSet n := fun B x => decide (x ∈ B)
  have markCard : ∀ B, cardinal (mark B) = B.card := by
    intro B
    let L := (List.finRange n).filter (mark B)
    change L.length = B.card
    have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
    rw [← List.toFinset_card_of_nodup nd]
    have eq : L.toFinset = B := by ext x; simp [L,mark]
    rw [eq]
  have ac : A.card = 11 := by
    change (high.erase s).card = 11
    rw [Finset.card_erase_of_mem hs,twelve]
  have mc : M.card = 6 := by
    change (A \ D).card = 6
    rw [Finset.card_sdiff_of_subset sub,ac,five]
  have sm : s ∉ M := fun hm => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1 rfl
  have sc : S.card = 7 := by
    change (insert s M).card = 7
    rw [Finset.card_insert_of_notMem sm,mc]
  have kept : ∀ t ∈ D, t ∉ S := by
    intro t hD hS
    rcases Finset.mem_insert.mp hS with he | ht
    · exact (Finset.mem_erase.mp (sub hD)).1 he
    · exact (Finset.mem_sdiff.mp ht).2 hD
  have notZ : z ∉ S := by
    intro hZ
    rcases Finset.mem_insert.mp hZ with zs | zm
    · exact hz (zs.symm ▸ hs)
    · exact hz (Finset.mem_erase.mp (Finset.mem_sdiff.mp zm).1).2
  have om : Omittable G (mark S) := by
    intro x hx
    have mem : x ∈ S := by simpa [mark] using hx
    rcases Finset.mem_insert.mp mem with xs | xm
    · subst x
      obtain ⟨t,td,st⟩ := retainedHubNeighbor
      have ht := (Finset.mem_erase.mp (sub td)).2
      exact ⟨z,t,(fun eq => hz (eq.symm ▸ ht)),leafEdge,st,
        by simp [mark,notZ],by simp [mark,kept t td]⟩
    · obtain ⟨xa,xd⟩ := Finset.mem_sdiff.mp xm
      obtain ⟨v,vd,w,wd,vw,xv,xw⟩ := covered x xa xd
      exact ⟨v,w,vw,xv,xw,by simp [mark,kept v vd],by simp [mark,kept w wd]⟩
  have size := (markCard S).trans sc
  have comp := cardinal_complement (mark S)
  have bound := (gammaTwo_spec G).2 _ ((omittable_complement_iff G _).mp om)
  exact ⟨mark S,om,size,by omega⟩

#print axioms Formal384b.H12ZeroCubicFiniteTransferDec12.sevenFromActualFive
end Formal384b.H12ZeroCubicFiniteTransferDec12
