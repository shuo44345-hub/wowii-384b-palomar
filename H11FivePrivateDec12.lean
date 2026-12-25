module

public import H11FivePickDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Five
open H11Rank
variable {n : Nat} {G : Graph n}
open Cycle
namespace Case
variable (B : Case G)

theorem hasT (p : Fin n) (pos : 1 ≤ B.d p) : ∃ t ∈ B.T, G.adj p t = true := by
  obtain ⟨t,h⟩ := Finset.card_pos.mp (show 0 < (nbr G B.T p).card from pos)
  exact ⟨t,Finset.mem_filter.mp h⟩

theorem privateRow {i : Fin n} (im : i ∈ B.M) (nz : B.Z.card = 0) :
    ∃ p ∈ B.S, G.adj p i = true := by
  obtain ⟨p,pp,only⟩ := B.privateSite i im
  have pos : 1 ≤ B.d p := by
    by_contra low
    have mem : p ∈ B.Z := Finset.mem_filter.mpr ⟨pp,by omega⟩
    have h : 0 < B.Z.card := Finset.card_pos.mpr ⟨p,mem⟩
    omega
  have upper : B.d p ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht v hv
    obtain ⟨tt,e⟩ := Finset.mem_filter.mp ht
    obtain ⟨vt,d⟩ := Finset.mem_filter.mp hv
    exact (only t tt e).trans (only v vt d).symm
  obtain ⟨t,tt,e⟩ := B.hasT p pos
  exact ⟨p,Finset.mem_filter.mpr ⟨pp,by omega⟩,only t tt e ▸ e⟩

theorem singletonNe {p i j : Fin n} (sp : p ∈ B.S) (it : i ∈ B.T) (jt : j ∈ B.T)
    (pi : G.adj p i = true) (pj : G.adj p j = true) : i = j :=
  Finset.card_le_one.mp (show (nbr G B.T p).card ≤ 1 from (Finset.mem_filter.mp sp).2.le)
    i (Finset.mem_filter.mpr ⟨it,pi⟩) j (Finset.mem_filter.mpr ⟨jt,pj⟩)

theorem privateCount (nz : B.Z.card = 0) :
    B.L.card = 4 ∧ B.E.card = 0 ∧ ∀ p ∈ B.S, ∃ i ∈ B.M, G.adj p i = true := by
  let W := B.S.filter (fun p => ∃ i ∈ B.M, G.adj p i = true)
  let f (i : Fin n) := if h : i ∈ B.M then Classical.choose (B.privateRow h nz) else i
  have val (i : Fin n) (im : i ∈ B.M) : f i ∈ B.S ∧ G.adj (f i) i = true := by
    unfold f
    rw [dif_pos im]
    exact Classical.choose_spec (B.privateRow im nz)
  have sub : B.M.image f ⊆ W := by
    intro p hp
    obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨(val i im).1,i,im,(val i im).2⟩
  have inj : Set.InjOn f (↑B.M : Set (Fin n)) := by
    intro i hi j hj e
    exact B.singletonNe (val i hi).1 (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
      (val i hi).2 (e.symm ▸ (val j hj).2)
  have mw := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at mw
  have ws : W ⊆ B.S := Finset.filter_subset _ _
  have wc := Finset.card_le_card ws
  obtain ⟨d,c,_⟩ := B.charges
  obtain ⟨span,_,e,ed⟩ := B.counts
  have bd := B.budget.1
  have eq : W = B.S := Finset.eq_of_subset_of_card_le ws (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro p h
  have hw : p ∈ W := eq.symm ▸ h
  exact (Finset.mem_filter.mp hw).2

theorem lc (nz : B.Z.card = 0) {p i j : Fin n}
    (pp : p ∈ B.P) (il : i ∈ B.L) (jl : j ∈ B.L) (ne : i ≠ j)
    (pi : G.adj p i = true) (pj : G.adj p j = true) : G.adj i j = true := by
  obtain ⟨_,noDouble,hits⟩ := B.privateCount nz
  obtain ⟨it,di⟩ := Finset.mem_filter.mp il
  obtain ⟨jt,dj⟩ := Finset.mem_filter.mp jl
  by_contra off
  apply B.pick it jt pp ne off
  · rw [bitBy _ _ _ ((G.symm _ _).trans pi),di]
  · rw [bitBy _ _ _ ((G.symm _ _).trans pj),dj]
  intro q hq blk
  have cap := B.blockSmall blk
  have low : B.d q ≠ 0 := by
    intro e
    have pos : 0 < B.Z.card := Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,e⟩⟩
    omega
  have high : B.d q ≠ 2 := by
    intro e
    have pos : 0 < B.E.card := Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,e⟩⟩
    omega
  obtain ⟨t,tm,qt⟩ := hits q (Finset.mem_filter.mpr ⟨hq,by omega⟩)
  obtain ⟨tt,dt⟩ := Finset.mem_filter.mp tm
  rcases blk t tt qt with rfl|rfl <;> omega

theorem allL (nz : B.Z.card = 0) (p : Fin n) (pp : p ∈ B.P) :
    degreeOn G B.L p = 2 := by
  have lim (q : Fin n) (qp : q ∈ B.P) : degreeOn G B.L q ≤ 2 := by
    by_cases pos : 0 < degreeOn G B.L q
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
      obtain ⟨il,qi⟩ := Finset.mem_filter.mp hi
      obtain ⟨it,di⟩ := Finset.mem_filter.mp il
      have sub : nbr G B.L q ⊆ touches G B.T i := by
        intro j hj
        obtain ⟨jl,qj⟩ := Finset.mem_filter.mp hj
        apply Finset.mem_filter.mpr
        refine ⟨(Finset.mem_filter.mp jl).1,?_⟩
        by_cases eq : j = i
        · exact Or.inl eq
        exact Or.inr (B.lc nz qp il jl (Ne.symm eq) qi qj)
      have b := Finset.card_le_card sub
      rw [touchDegree G _ i it,show degreeOn G B.T i = 1 from di] at b
      exact b
    · omega
  have l := (B.privateCount nz).1
  have row (i : Fin n) (il : i ∈ B.L) : 3 ≤ degreeOn G B.P i +
      (if B.h i = 3 then 1 else 0) := by
    obtain ⟨it,di⟩ := Finset.mem_filter.mp il
    have f := B.tfloor i it
    have d := B.parts i
    change 3 ≤ B.a i + _
    split <;> omega
  have few : (B.L.filter (fun i => B.h i = 3)).card ≤ 2 := by
    apply Nat.le_trans _ B.rareCap
    apply Finset.card_le_card
    intro i h
    obtain ⟨il,d⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp il).1,d⟩
  have lower := Finset.sum_le_sum row
  rw [constantCount,l,Finset.sum_add_distrib,weightedCount,one_mul,cross G B.L B.P] at lower
  have a := lim p pp
  by_contra ne
  have strict := Finset.sum_lt_sum lim ⟨p,pp,by omega⟩
  rw [constantCount,B.size] at strict
  omega

#print axioms privateCount
#print axioms allL
end Case
end Formal384b.H11SinglePendant.Five
