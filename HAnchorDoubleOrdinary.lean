module

public import HAnchorDoubleBudget

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

variable (K : Frame m G t p q d v e f A B)
include D K

theorem leafCheap (ne : a ≠ d) {x} (xw : x ∈ D.W) (out : x ∉ D.Special) :
    G.trianglesAt x ≤ 2*m-4 := by
  have bound := (D.covers xw out).bound
  rw [Finset.card_sdiff_of_subset D.ctrB,D.toSolo.bSize,D.ctrSize] at bound
  have cost := D.sideBudget K ne
  have width := D.width
  omega

theorem allA (ne : a ≠ d) (x) (xa : x ∈ A)
    (off : x ∉ (({p,q} ∪ D.Special) ∪ K.Special : Nodes n)) :
    G.trianglesAt x ≤ 2*m-4 := by
  have width := D.width
  have free : x ∉ ({p,q} : Nodes n) := fun h =>
    off (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have left : x ∉ D.Special := fun h => off (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have right : x ∉ K.Special := fun h => off (Finset.mem_union_right _ h)
  by_cases ax : x = a
  · subst x; have h := D.aRank; omega
  by_cases dx : x = d
  · subst x; have h := K.aRank; omega
  by_cases zero : degreeOn G A x = 0
  · have sub : nbr G Finset.univ x ⊆ B := by
      intro y hy
      have edge := (Finset.mem_filter.mp hy).2
      have hit := D.toSolo.highOnly (D.toSolo.aHigh xa) free _ edge
      rw [← D.cut.cover] at hit
      exact (Finset.mem_union.mp hit).resolve_left (fun ya =>
        (Nat.ne_of_gt (show 0 < degreeOn G A x from
          Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨ya,edge⟩⟩)) zero)
    rw [trueRank]
    have total := D.totalBudget K ne
    exact (edgeMono G sub).trans (by omega)
  have pos : 1 ≤ degreeOn G A x := by omega
  by_cases xu : x = u
  · have xv : x ≠ v := by
      intro xv
      have aX : G.adj a x = true := xu.symm ▸ D.ua.2
      have dX : G.adj d x = true := xv.symm ▸ K.ua.2
      exact ne (D.thin xa free a d ((G.symm _ _).trans aX) ((G.symm _ _).trans dX)
        (D.cut.toRule.out D.aa) (D.cut.toRule.out K.aa))
    exact K.leafCheap D ne.symm (K.toW xa free dx xv pos) right
  exact D.leafCheap K ne (D.toW xa free ax xu pos) left

theorem yCheap (ne : a ≠ d) {y} (yb : y ∈ B)
    (out : y ∉ D.X) (left : y ∉ D.Ctr) (right : y ∉ K.Ctr) :
    G.trianglesAt y ≤ 2*m-4 := by
  have width := D.width
  have ythin := D.quietB K ne yb out left right
  have bound := ythin.bound
  have size := D.pSize
  have small := D.pBound
  by_contra high
  have flat : G.trianglesAt y = edgeCount G D.P + D.P.card := by omega
  obtain ⟨z,full⟩ := ythin.tight (by omega) flat
  have zb : z ∈ B := by
    have highZ := D.toSolo.highOnly (D.toSolo.bHigh yb) (D.toSolo.bOff yb) _ full.edge
    rw [← D.cut.cover] at highZ
    rcases Finset.mem_union.mp highZ with za | zb
    · have zf : z ∈ flimsy G A B {p,q} := by
        by_contra off
        exact full.out (Finset.mem_sdiff.mpr ⟨za,off⟩)
      rw [D.roster K ne,Finset.mem_insert,Finset.mem_singleton] at zf
      rcases zf with e|e
      · subst z
        exact False.elim (left ((D.centers _).mpr ⟨yb,(G.symm _ _).trans full.edge⟩))
      subst z
      exact False.elim (right ((K.centers _).mpr ⟨yb,(G.symm _ _).trans full.edge⟩))
    exact zb
  have zx : z ∉ D.X := by
    intro anchor
    obtain ⟨r,rl,eq⟩ := D.witness anchor
    have rp := (Finset.mem_filter.mp rl).1
    have mem : y ∈ nbr G B r := Finset.mem_filter.mpr
      ⟨yb,(G.symm _ _).trans (full.seen r (D.roots rp))⟩
    rw [eq,Finset.mem_singleton] at mem
    exact edgeNe G full.edge mem
  have dl : z ∉ D.Ctr := by
    intro h
    have lim := D.notFull h full.other
    omega
  have kr : z ∉ K.Ctr := by
    intro h
    have lim : edgeCount G D.P ≤ 2 := K.notFull h full.other
    omega
  have twin := (D.quietB K ne zb zx dl kr).twin (fun h => D.cut.toRule.out (D.pa h) yb) full
  exact edgeNe G full.edge (D.C.unique (D.toSolo.bHigh yb) (D.toSolo.bHigh zb)
    (flat.trans twin.symm))

theorem allB (ne : a ≠ d) (y) (yb : y ∈ B)
    (out : y ∉ ((D.High ∪ K.High) ∪ D.X)) :
    G.trianglesAt y ≤ 2*m-4 := by
  have offX : y ∉ D.X := fun h => out (Finset.mem_union_right _ h)
  apply Nat.le_of_not_gt
  intro high
  have left : y ∉ D.Ctr := fun h =>
    out (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,high⟩)))
  have right : y ∉ K.Ctr := fun h =>
    out (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,high⟩)))
  exact (Nat.not_lt.mpr (D.yCheap K ne yb offX left right)) high

#print axioms allA
#print axioms yCheap
#print axioms allB

end Frame
end Formal384b.Anchored.DoubleA
