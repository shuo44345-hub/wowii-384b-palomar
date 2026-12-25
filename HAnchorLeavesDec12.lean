module

public import HAnchorThinDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

/-- Extract a separate representative leaf for each edge not internal
to the center set.  The representatives are pairwise nonadjacent. -/
theorem leaves (G : Graph n) (N C : Nodes n)
    (thin : ∀ x ∈ N, x ∉ C → degreeOn G N x ≤ 1) :
    ∃ L ⊆ N, (∀ x ∈ L, x ∉ C) ∧ (∀ x ∈ L, 1 ≤ degreeOn G N x) ∧
      (∀ x ∈ L, ∀ y ∈ L, G.adj x y ≠ true) ∧ edgeCount G N ≤ edgeCount G C + L.card := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    by_cases sub : N ⊆ C
    · exact ⟨∅,Finset.empty_subset _,by simp,by simp,by simp,by simpa using edgeMono G sub⟩
    obtain ⟨x,xn,out⟩ := Finset.not_subset.mp sub
    have cut := Finset.erase_subset x N
    obtain ⟨L,le,off,active,free,bound⟩ := ih _ (Finset.erase_ssubset xn)
      (fun y hy yo => (degreeMono G cut y).trans (thin y (cut hy) yo))
    have low (y : Fin n) (hy : y ∈ L) : 1 ≤ degreeOn G N y :=
      (active y hy).trans (degreeMono G cut y)
    have eq := H11Strict.edgeErase G xn
    by_cases iso : degreeOn G N x = 0
    · exact ⟨L,le.trans cut,off,low,free,by omega⟩
    have one := thin x xn out
    have xmiss (y : Fin n) (hy : y ∈ L) : G.adj y x ≠ true := by
      intro e
      have h := degreeAdd G (N.erase x) x y (Finset.notMem_erase _ _)
      rw [Finset.insert_erase xn,bitBy G y x e] at h
      have pos := active y hy
      have cap := thin y (cut (le hy)) (off y hy)
      omega
    refine ⟨insert x L,Finset.insert_subset xn (le.trans cut),?_,?_,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with e | h
      · subst y; exact out
      · exact off y h
    · intro y hy
      rcases Finset.mem_insert.mp hy with e | h
      · subst y; omega
      · exact low y h
    · intro y hy z hz
      rcases Finset.mem_insert.mp hy with e | h <;> rcases Finset.mem_insert.mp hz with f | k
      · subst y; subst z; simp [G.loopless]
      · subst y; rw [G.symm]; exact xmiss z k
      · subst z; exact xmiss y h
      · exact free y h z k
    · rw [Finset.card_insert_of_notMem (show x ∉ L from
        fun h => Finset.notMem_erase _ _ (le h))]
      omega

#print axioms leaves
end Formal384b.Anchored
