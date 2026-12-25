module

public import HAnyEarFrameDec12

@[expose] public section

namespace Formal384b.FreeEar
open H11Rank (degreeOn nbr edgeCount edgeInsert twiceEdges oriented)
open H11SinglePendant (actualHigh memHigh edgeNe)
open H11SinglePendant.Cycle (degreeAdd bitBy pairEdges bitLe)
open H11Strict (Nodes fragile fragIn trueRank Thin)
set_option maxHeartbeats 260000
variable {n : Nat} {G : Graph n} {U A B : Nodes n} {t x y : Fin n}

/-- Only vertices incident with at least one internal edge need be counted. -/
theorem count_active (G : Graph n) (S D : Nodes n)
    (cover : ∀ v ∈ S, ∀ w ∈ S, G.adj v w = true → v ∈ D) :
    edgeCount G S ≤ edgeCount G D := by
  have eq : (∑ v ∈ S ∩ D, degreeOn G S v) = ∑ v ∈ S, degreeOn G S v := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro v vs out
    unfold degreeOn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨ws,vw⟩ := Finset.mem_filter.mp hw
    exact out (Finset.mem_inter.mpr ⟨vs,cover v vs w ws vw⟩)
  have le : (∑ v ∈ S, degreeOn G S v) ≤ ∑ v ∈ D, degreeOn G D v := by
    rw [← eq]
    refine Nat.le_trans (Finset.sum_le_sum (g := fun v => degreeOn G D v) ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _))
    intro v hv
    unfold degreeOn
    apply Finset.card_le_card
    intro w hw
    obtain ⟨ws,vw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨cover w ws v (Finset.mem_inter.mp hv).1 ((G.symm _ _).trans vw),vw⟩
  rw [twiceEdges,twiceEdges] at le
  omega

theorem isolated (G : Graph n) (N : Nodes n) (x : Fin n)
    (no : ∀ v ∈ N, G.adj x v ≠ true) : degreeOn G N x = 0 := by
  unfold degreeOn
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨vn,xv⟩ := Finset.mem_filter.mp hv
  exact no _ vn xv

namespace Frame
variable (F : Frame G U t x y)
include F

theorem pinned (C : Pair G A B) (cover : A ∪ B = U)
    (left : Shut G A t x y) (right : Shut G B t y x) :
    G.trianglesAt x = edgeCount G (nbr G A x) + 1 := by
  let N := nbr G A x
  have sub : N ⊆ A := Finset.filter_subset _ _
  have into : A ⊆ U := by rw [← cover]; exact Finset.subset_union_left
  have tn : t ∉ N := fun h => F.out (into (sub h))
  have yn : y ∉ N := fun h => F.yo (into (sub h))
  have yt : y ∉ insert t N := by simp [Ne.symm F.ty,yn]
  have eq : nbr G Finset.univ x = insert y (insert t N) := by
    ext v
    simp only [nbr,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro e
      rcases left v e with vt | vy | va
      · exact Or.inr (Or.inl vt)
      · exact Or.inl vy
      exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨va,e⟩))
    · rintro (rfl | rfl | h)
      · exact F.ear.2.2.2.2.2
      · exact (G.symm _ _).trans F.ear.2.2.2.1
      exact (Finset.mem_filter.mp h).2
  have quietT : degreeOn G N t = 0 := by
    apply isolated
    intro v vn tv
    exact F.noTip v (into (sub vn)) ((G.symm _ _).trans tv)
  have quietY : degreeOn G N y = 0 := by
    apply isolated
    intro v vn yv
    rcases right v yv with vt | vx | vb
    · exact tn (vt ▸ vn)
    · exact F.xo (vx ▸ into (sub vn))
    exact C.outside (sub vn) vb
  rw [trueRank,eq,edgeInsert G _ _ yt,edgeInsert G _ _ tn,degreeAdd G N t y tn,
    bitBy G y t ((G.symm _ _).trans F.ear.2.2.2.2.1),quietY,quietT]

theorem contact (C : Pair G A B) (cover : A ∪ B = U)
    (v : Fin n) (vn : v ∈ nbr G A x) (w : Fin n) (wn : w ∈ nbr G A x)
    (vw : G.adj v w = true) : ∃ z ∈ fragile G B, G.adj z v = true := by
  obtain ⟨va,xv⟩ := Finset.mem_filter.mp vn
  obtain ⟨wa,_⟩ := Finset.mem_filter.mp wn
  have intoB : B ⊆ U := by rw [← cover]; exact Finset.subset_union_right
  have intoA : A ⊆ U := by rw [← cover]; exact Finset.subset_union_left
  apply C.blocked va
  intro thin
  have eq := thin x w ((G.symm _ _).trans xv) vw (fun h => F.xo (intoB h)) (C.outside wa)
  exact F.xo (eq.symm ▸ intoA wa)

/-- Two guards must be charged to the opposite color. If that color has
only one fragile site, the root itself uses a small-rank slot. -/
theorem charge (C : Pair G A B) (cover : A ∪ B = U)
    (left : Shut G A t x y) (right : Shut G B t y x) :
    2 ≤ (fragile G B).card + (if G.trianglesAt x ≤ 3 then 1 else 0) := by
  have rank := F.pinned C cover left right
  have low := F.rank x ((memHigh G x).mpr F.ear.2.1)
  have pay := F.contact C cover
  by_cases zero : (fragile G B).card = 0
  · have le := count_active G (nbr G A x) ∅ (by
      intro v vn w wn vw
      obtain ⟨z,zh,_⟩ := pay v vn w wn vw
      rw [Finset.card_eq_zero.mp zero] at zh
      exact False.elim (Finset.notMem_empty _ zh))
    have empty : edgeCount G ∅ = 0 := by simp [edgeCount]
    omega
  by_cases one : (fragile G B).card = 1
  · obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
    have zf : z ∈ fragile G B := by rw [hz]; simp
    have pair : (nbr G A z).card = 2 := (C.swap.shape z zf).2.1
    have le := count_active G (nbr G A x) (nbr G A z) (by
      intro v vn w wn vw
      obtain ⟨u,uf,uv⟩ := pay v vn w wn vw
      rw [hz,Finset.mem_singleton] at uf
      subst u
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp vn).1,uv⟩)
    obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp pair
    rw [eq,pairEdges G a b ab] at le
    have bit := bitLe G a b
    split <;> omega
  omega

end Frame
#print axioms count_active
#print axioms Frame.pinned
#print axioms Frame.charge
end Formal384b.FreeEar
