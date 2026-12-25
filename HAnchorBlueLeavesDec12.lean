module

public import HAnchorBlueThirdDec12
public import HAnchorBlueIsolateDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}
namespace Blue
variable (F : Blue S f g)
include F

theorem outsideR (z : Fin n) (zv : z ∈ F.V) (zf : z ≠ f)
    (pos : 1 ≤ degreeOn G B z) (no : ¬ F.frame.Intruder z) :
    ∀ x ∈ F.R, G.adj z x ≠ true := by
  intro x xr zx
  exact no ⟨zv,zf,pos,x,xr,(G.symm _ _).trans zx⟩

theorem weakLeaf (z : Fin n) (zv : z ∈ F.V) (no : ¬ F.frame.Intruder z) :
    G.trianglesAt z ≤ 2*m-3 := by
  have width := S.width
  by_cases zf : z = f
  · subst z
    have le := F.fLow
    omega
  by_cases iso : degreeOn G B z = 0
  · have le := F.isolate z zv iso
    omega
  have thin := F.rThin z zv (F.outsideR z zv zf (by omega) no)
  have pay := thin.bound
  have edges := F.rSparse
  have size := F.poolSize
  omega

theorem leafMate (no : ¬ ∃ v, F.frame.Intruder v) (empty : S.X.card = 0)
    (z : Fin n) (zv : z ∈ F.V) (zf : z ≠ f)
    (miss : ∀ x ∈ F.R, G.adj z x ≠ true)
    (eq : G.trianglesAt z = edgeCount G F.pool + F.pool.card) : False := by
  have thin := F.rThin z zv miss
  have pos : 0 < F.pool.card := by
    have m6 := S.width
    have size := F.poolSize
    have le := F.lOne
    omega
  obtain ⟨w,h⟩ := thin.tight pos eq
  have wb : w ∈ B := by
    by_contra out
    exact h.out (Finset.mem_sdiff.mpr
      ⟨F.seesPool zv h.edge out,fun wr => miss w wr h.edge⟩)
  have noAnchor (y : Fin n) : y ∉ S.X := by
    rw [Finset.card_eq_zero.mp empty]
    exact Finset.notMem_empty _
  have wf : w ≠ f := by
    intro e
    subst w
    exact F.vf zv ((G.symm _ _).trans h.edge)
  have wg : w ≠ g := by
    intro e
    subst w
    exact zf (F.thin F.gb (noAnchor g) z f ((G.symm _ _).trans h.edge)
      ((G.symm _ _).trans F.fg) (S.cut.toRule.swap.out (F.vb zv)) (S.cut.toRule.swap.out F.fb))
  have wv : w ∈ F.V :=
    Finset.mem_erase.mpr ⟨wg,Finset.mem_sdiff.mpr ⟨wb,noAnchor w⟩⟩
  have active : 1 ≤ degreeOn G B w :=
    Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨F.vb zv,(G.symm _ _).trans h.edge⟩⟩
  have wm := F.outsideR w wv wf active (fun hw => no ⟨w,hw⟩)
  have zo : z ∉ F.pool := fun zp =>
    S.cut.toRule.swap.out (F.vb zv) (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp zp).1).1
  have tie := (F.rThin w wv wm).twin zo h
  exact edgeNe G h.edge (S.C.unique (S.bHigh (F.vb zv)) (S.bHigh wb) (eq.trans tie.symm))

theorem strongLeaf (no : ¬ ∃ v, F.frame.Intruder v) (z : Fin n) (zv : z ∈ F.V) :
    G.trianglesAt z ≤ 2*m-4 := by
  have width := S.width
  by_cases zf : z = f
  · subst z
    have le := F.fLow
    omega
  by_cases iso : degreeOn G B z = 0
  · exact F.isolate z zv iso
  have miss := F.outsideR z zv zf (by omega) (fun h => no ⟨z,h⟩)
  have pay := (F.rThin z zv miss).bound
  have edges := F.rSparse
  have size := F.poolSize
  have xl := F.width
  by_contra large
  exact F.leafMate no (by omega) z zv zf miss (by omega)

end Blue
#print axioms Blue.weakLeaf
#print axioms Blue.leafMate
#print axioms Blue.strongLeaf
end Formal384b.Anchored
