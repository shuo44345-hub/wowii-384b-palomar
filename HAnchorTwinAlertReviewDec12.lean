module

public import HAnchorTwinTradeReviewDec12
public import HAnchorTwinCheapDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

def Alert (w : Fin n) : Prop :=
  w ∈ F.right.V ∧ w ≠ c ∧ ∀ y ∈ F.right.R, y ∉ ({p,q} : Nodes n) ∧
    (∀ z ∈ F.right.R, G.adj y z ≠ true) ∧ nbr G B y = {c,v,w}

theorem activeAlert (hit : F.right.Intruder w) : F.Alert w := by
  refine ⟨hit.1,hit.2.1,?_⟩
  intro y yr
  exact ⟨(F.right.triple hit y yr).1,(F.right.exposed hit y yr).2.1,
    (F.right.triple hit y yr).2.1⟩

theorem uniqueHit (hit : F.Alert w) {z} (zv : z ∈ F.right.V) (zc : z ≠ c)
    {y} (yr : y ∈ F.right.R) (yz : G.adj y z = true) : z = w := by
  have h : z ∈ nbr G B y := Finset.mem_filter.mpr ⟨F.right.vb zv,yz⟩
  rw [(hit.2.2 y yr).2.2] at h
  simpa [zc,F.right.vg zv] using h

theorem onlyAlert (hit : F.Alert w) {z} (other : F.Alert z) : z = w := by
  obtain ⟨y,yr⟩ := Finset.card_pos.mp (show 0 < F.right.R.card by rw [F.right.rSize];decide)
  have h : z ∈ nbr G B y := by rw [(other.2.2 y yr).2.2];simp
  exact F.uniqueHit hit other.1 other.2.1 yr (Finset.mem_filter.mp h).2

theorem crossAlert (ww : w ∈ F.W) {i j : Fin n} (ip : i ∈ F.left.R)
    (jq : j ∈ F.right.R) (iw : G.adj i w = true) (jw : G.adj j w = true) :
    F.Alert w := by
  have wv := F.wRight ww
  have wc := (F.wInfo ww).2.2.2.1
  have sees (y) (yr : y ∈ F.right.R) : G.adj y w = true := by
    by_cases yj : y = j
    · subst y;exact jw
    obtain ⟨b,br,bj,_,bw,_⟩ := F.exchange ww ip jq iw jw
    rw [F.right.peer jq br bj yr yj]
    exact bw
  refine ⟨wv,wc,?_⟩
  intro y yr
  obtain ⟨b,br,by'⟩ := F.right.other y yr
  obtain ⟨z,zr,zb,d,_,miss⟩ := F.exchange ww ip br iw (sees b br)
  have zy := F.right.peer br yr by'.symm zr zb
  subst z
  have none (x : Fin n) (xr : x ∈ F.right.R) : G.adj y x ≠ true := by
    by_cases e : x = y
    · subst x; simp [G.loopless]
    rw [F.right.peer yr br by' xr e]; exact miss
  have yv : G.adj y v = true := by
    obtain ⟨x,yx,cx⟩ := S.C.paid y c (F.right.seen yr)
    have hi := S.highOnly (S.bHigh F.right.fb) (S.bOff F.right.fb) x cx
    rw [← S.cut.cover] at hi
    rcases Finset.mem_union.mp hi with xa|xb
    · exact False.elim (none x (Finset.mem_filter.mpr ⟨xa,cx⟩) yx)
    have h : x ∈ nbr G B c := Finset.mem_filter.mpr ⟨xb,cx⟩
    rw [F.right.mate,Finset.mem_singleton] at h
    subst x; exact yx
  have sub : ({c,v,w} : Nodes n) ⊆ nbr G B y :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨F.right.fb,F.right.seen yr⟩)
      (Finset.insert_subset (Finset.mem_filter.mpr ⟨F.right.gb,yv⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨F.wB ww,sees y yr⟩)))
  have three : ({c,v,w} : Nodes n).card = 3 := by
    simp [F.right.ne,wc.symm,(F.right.vg wv).symm]
  have le : 3 ≤ degreeOn G B y := three ▸ Finset.card_le_card sub
  have yp : y ∉ ({p,q} : Nodes n) := by
    intro pin
    have off := S.rootOff y pin
    omega
  rw [S.offA (F.right.ra yr) yp] at d
  have bound : (nbr G B y).card ≤ ({c,v,w} : Nodes n).card := d.le.trans three.ge
  exact ⟨yp,none,(Finset.eq_of_subset_of_card_le sub bound).symm⟩

theorem outside (ww : w ∈ F.W) (h : ¬ F.Alert w) :
    (∀ x ∈ F.left.R, G.adj x w ≠ true) ∨ (∀ x ∈ F.right.R, G.adj x w ≠ true) := by
  by_cases no : ∀ x ∈ F.left.R, G.adj x w ≠ true
  · exact .inl no
  simp only [not_forall,not_not] at no
  obtain ⟨i,ip,iw⟩ := no
  exact .inr fun _ jq jw => h (F.crossAlert ww ip jq iw jw)

end BlueDuo
#print axioms BlueDuo.crossAlert
#print axioms BlueDuo.onlyAlert
end Formal384b.Anchored
