module

public import H12TwoDisjoint
public import H12TwoShared

@[expose] public section
namespace Formal384b.H12Two
open H11Rank (degreeOn)
variable {n : Nat} {G : Graph n}

theorem pairEq (S : Finset (Fin n)) (card : S.card = 2)
    (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) :
    S = {a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  · simp [ab,card]

theorem Frame.pCharge (F : Frame G) (p u : Fin n)
    (hp : p ∈ F.P) (hu : u ∈ F.P) (ne : p ≠ u) :
    degreeOn G F.P p = (G.adj p u).toNat := by
  rw [pairEq F.P F.twoP p u hp hu ne,degInsert _ _ _ _ (by simp [ne]),G.loopless]
  cases h : G.adj p u <;> simp [degreeOn,Finset.filter_singleton,h]

theorem Frame.singleP (F : Frame G) (d : Disjoint F.P F.R) (p : Fin n) (hp : p ∈ F.P) :
    (F.bad p).card ≤ 6 := by
  by_cases non : (F.bad p).Nonempty
  · obtain ⟨a,ha⟩ := non
    obtain ⟨menuA,off,low⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,_,ua,_,hit,_,_⟩ := F.choice d a menuA
    have ne : p ≠ a.1.1 := fun eq => off (eq.symm ▸ hit)
    have floor : 4 ≤ F.d p := F.floor p (F.ps hp)
    have miss : p ∉ F.R := fun e => Finset.disjoint_left.mp d hp e
    simp only [Frame.d,weight,F.split d p,F.pCharge p a.1.1 hp ua ne,
      if_pos hp,if_neg miss] at floor
    unfold chargeAt at low
    have spare : 2 ≤ degreeOn G F.R p + degreeOn G F.W p := by omega
    have sub : F.bad p ⊆ ((F.P.erase p ×ˢ avoid G p F.R) ×ˢ (avoid G p F.W).powersetCard 2) := by
      intro b hb
      obtain ⟨menuB,m,cost⟩ := Finset.mem_filter.mp hb
      obtain ⟨pr,hT⟩ := Finset.mem_product.mp menuB
      obtain ⟨up,rr⟩ := Finset.mem_product.mp pr
      obtain ⟨ts,tc⟩ := Finset.mem_powersetCard.mp hT
      have dif : p ≠ b.1.1 := fun eq => m (Finset.mem_insert.mpr (Or.inl eq))
      have unit := F.pGuard p hp b.1.1 up dif
      unfold chargeAt at cost
      have zero : degreeOn G b.2 p = 0 := by omega
      have no : G.adj p b.1.2 ≠ true := by
        intro edge
        rw [edge] at cost
        change _ + 1 + _ < 2 at cost
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨Ne.symm dif,up⟩,(memAvoid G p _ _).mpr ⟨rr,no⟩⟩,
        Finset.mem_powersetCard.mpr ⟨avoidIfZero G p _ _ ts zero,tc⟩⟩
    apply (Finset.card_le_card sub).trans
    rw [Finset.card_product,Finset.card_product,Finset.card_erase_of_mem hp,
      Finset.card_powersetCard,sizeAvoid,sizeAvoid,F.twoP,F.twoR,F.five d]
    have ir : degreeOn G F.R p < 3 := by have u := degBound G p F.R; have v := F.twoR; omega
    have iw : degreeOn G F.W p < 6 := by have u := degBound G p F.W; have v := F.five d; omega
    simpa using disjointPort ⟨_,ir⟩ ⟨_,iw⟩ spare
  · rw [Finset.not_nonempty_iff_eq_empty.mp non]
    simp

theorem Frame.disjoint (F : Frame G) (d : Disjoint F.P F.R) : ∃ B, Good F B := by
  have sub : F.W ⊆ F.U := Finset.sdiff_subset
  have cap := F.budget F.W sub
  have w := charge F.W F.d (fun x => (F.bad x).card) 3 4 (F.singleW d)
  rw [F.five d] at w
  have p : (∑ x ∈ F.P, (F.bad x).card) ≤ 12 := by
    refine (Finset.sum_le_sum (F.singleP d)).trans ?_
    simp [F.twoP]
  have sep : Disjoint F.P F.W := by
    exact Finset.disjoint_left.mpr (fun {x} h h' => ((F.rem x).mp h').2.1 h)
  have cost : (∑ x ∈ F.P ∪ F.W, (F.bad x).card) < F.pool.card := by
    rw [Finset.sum_union sep,F.forty d]
    omega
  obtain ⟨a,ha,ok⟩ := chooseOutside F.pool _ F.bad cost
  obtain ⟨suba,c,pa,ra,hp,hr,costAt⟩ := F.choice d a ha
  refine ⟨chosen a,suba,c,⟨_,pa,hp⟩,⟨_,ra,hr⟩,?_⟩
  intro v vu off
  rw [costAt]
  by_cases vr : v ∈ F.R
  · have ne : v ≠ a.1.2 := fun eq => off (eq.symm ▸ hr)
    obtain ⟨vs,va⟩ := F.rGuard v vr _ ra ne
    unfold chargeAt
    rw [vs,va]
    change 2 ≤ 1 + _ + 1 + _
    omega
  · have inside : v ∈ F.P ∪ F.W := by
      by_cases vp : v ∈ F.P
      · exact Finset.mem_union_left _ vp
      · exact Finset.mem_union_right _ ((F.rem _).mpr ⟨vu,vp,vr⟩)
    exact le_of_not_gt (fun lt => ok v inside (Finset.mem_filter.mpr ⟨ha,off,lt⟩))

theorem Frame.four (F : Frame G) : ∃ B, Good F B := by
  by_cases d : Disjoint F.P F.R
  · exact F.disjoint d
  obtain ⟨p,pp,pr⟩ := Finset.not_disjoint_iff.mp d
  have other (V : Finset (Fin n)) (two : V.card = 2) (pv : p ∈ V) :
      ∃ q ∈ V, p ≠ q := by
    have e : (V.erase p).card = 1 := by rw [Finset.card_erase_of_mem pv,two]
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (V.erase p).card by omega)
    exact ⟨q,(Finset.mem_erase.mp hq).2,Ne.symm (Finset.mem_erase.mp hq).1⟩
  obtain ⟨q,qp,pq⟩ := other F.P F.twoP pp
  obtain ⟨t,tr,pt⟩ := other F.R F.twoR pr
  have P := pairEq F.P F.twoP p q pp qp pq
  have R := pairEq F.R F.twoR p t pr tr pt
  have qt : q ≠ t := by
    intro e
    subst t
    exact F.distinct (P.trans R.symm)
  exact shared F p q t pq pt qt P R

#print axioms Formal384b.H12Two.Frame.singleP
#print axioms Formal384b.H12Two.Frame.disjoint
#print axioms Formal384b.H12Two.Frame.four
end Formal384b.H12Two
