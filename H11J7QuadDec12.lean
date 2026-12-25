module

public import H11J7TripleSetupDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven.Counter
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {B : Counter G}

def low (B : Counter G) := B.R.filter (fun r => (B.N r).card = 2)
def live (B : Counter G) := B.M.filter (fun v => ∃ w ∈ B.M, G.adj v w = true)
def allows (B : Counter G) (v : Fin n) :=
  v ∈ B.live ∧ (3 ≤ B.X.card ∨ v ∉ B.X) ∧ (3 ≤ B.Y.card ∨ v ∉ B.Y)

structure Quad (B : Counter G) : Prop where
  three : B.R.card = 3
  four : B.M.card = 4

namespace Quad
variable (Q : B.Quad)

theorem flip (Q : B.Quad) : B.flip.Quad := by
  constructor
  · rw [B.flipR,Q.three]
  · rw [B.flipM,Q.four]

theorem partition (Q : B.Quad) : B.J = B.R ∪ B.M := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset B.rj B.mj)
  have dj : Disjoint B.R B.M := Finset.disjoint_left.mpr (fun t ht => B.rm _ ht)
  rw [Finset.card_union_of_disjoint dj,Q.three,Q.four,show B.J.card = 7 from B.seven]

theorem sparseR (Q : B.Quad) (t : Fin n) (tr : t ∈ B.R) : (B.N t ∩ B.R).card ≤ 1 := by
  have sub : insert t (B.N t ∩ B.R) ⊆ B.R :=
    Finset.insert_subset_iff.mpr ⟨tr,Finset.inter_subset_right⟩
  have nt : t ∉ B.N t ∩ B.R := fun h => edgeNe G
    (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2 rfl
  obtain ⟨u,ur,ut,off⟩ := B.uncovered t (B.rj tr)
  have miss : u ∉ insert t (B.N t ∩ B.R) := by
    intro h
    rcases Finset.mem_insert.mp h with eq | h
    · exact ut eq
    · exact off ((G.symm _ _).trans (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2)
  have lt := Finset.card_lt_card (show insert t (B.N t ∩ B.R) ⊂ B.R from
    ⟨sub,fun h => miss (h ur)⟩)
  rw [Finset.card_insert_of_notMem nt,Q.three] at lt
  omega

theorem eraseSecure (B : Counter G) (v z : Fin n) (size : 2 ≤ (B.N z).card)
    (sub : B.N z ⊆ B.M) (ok : 3 ≤ (B.N z).card ∨ v ∉ B.N z) :
    B.secure (B.M.erase v) z := by
  apply B.setSecure _ ((B.N z).erase v)
  · intro t ht
    obtain ⟨tv,tn⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_erase.mpr ⟨tv,sub tn⟩
  · by_cases h : v ∈ B.N z
    · have large := ok.resolve_right (fun no => no h)
      rw [Finset.card_erase_of_mem h]
      omega
    · rw [Finset.erase_eq_of_notMem h]
      exact size
  · intro t ht
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2

theorem failed (Q : B.Quad) (v : Fin n) (ok : B.allows v) :
    ∃ t ∈ B.low, B.N t ∩ B.M = {v} ∧ ∃ u ∈ B.R, G.adj t u = true := by
  obtain ⟨live,hx,hy⟩ := ok
  obtain ⟨vm,w,wm,vw⟩ := Finset.mem_filter.mp live
  let K := B.M.erase v
  have kj : K ⊆ B.J := Finset.Subset.trans (Finset.erase_subset _ _) B.mj
  have small : K.card ≤ 3 := by unfold K; rw [Finset.card_erase_of_mem vm,Q.four]
  obtain ⟨t,tj,om,_,none⟩ := B.failure K (Finset.Subset.trans kj B.ju) small
    (fun h => B.outF (kj h))
    (eraseSecure B v B.x B.sizes.1 B.xm hx) (eraseSecure B v B.y B.sizes.2.1 B.ym hy)
  have tr : t ∈ B.R := by
    rw [Q.partition] at tj
    rcases Finset.mem_union.mp tj with tr | tm
    · exact tr
    have tv : t = v := by
      by_contra h
      exact om (Finset.mem_erase.mpr ⟨h,tm⟩)
    subst t
    exact False.elim (none w (Finset.mem_erase.mpr ⟨(edgeNe G vw).symm,wm⟩) vw)
  have limit : B.N t ∩ B.M ⊆ ({v} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨zn,zm⟩ := Finset.mem_inter.mp hz
    apply Finset.mem_singleton.mpr
    by_contra ne
    exact none z (Finset.mem_erase.mpr ⟨ne,zm⟩) (Finset.mem_filter.mp zn).2
  have cover : B.N t ⊆ (B.N t ∩ B.R) ∪ (B.N t ∩ B.M) := by
    intro z hz
    have zj := B.nj _ hz
    rw [Q.partition] at zj
    apply Finset.mem_union.mpr
    exact (Finset.mem_union.mp zj).imp
      (fun h => Finset.mem_inter.mpr ⟨hz,h⟩) (fun h => Finset.mem_inter.mpr ⟨hz,h⟩)
  have lower := B.twoR _ tr
  have upper := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have left := Q.sparseR _ tr
  have right := Finset.card_le_card limit
  rw [Finset.card_singleton] at right
  refine ⟨t,Finset.mem_filter.mpr ⟨tr,by omega⟩,
    Finset.eq_of_subset_of_card_le limit (by rw [Finset.card_singleton]; omega),?_⟩
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (B.N t ∩ B.R).card by omega)
  obtain ⟨un,ur⟩ := Finset.mem_inter.mp hu
  exact ⟨u,ur,(Finset.mem_filter.mp un).2⟩

theorem charge (Q : B.Quad) (V : Finset (Fin n)) (works : ∀ v ∈ V, B.allows v) :
    V.card ≤ B.low.card := by
  classical
  let bad := fun t : Fin n => V.filter (fun v => B.N t ∩ B.M = {v})
  have cost (t : Fin n) (_ : t ∈ B.low) : (bad t).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv w hw
    have eq : ({v} : Finset (Fin n)) = {w} :=
      (Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2
    simpa using eq
  have total := Finset.sum_le_sum cost
  rw [constantCount] at total
  by_contra h
  obtain ⟨v,hv,unblocked⟩ := escapes V B.low bad (by omega)
  obtain ⟨t,tl,only,_⟩ := Q.failed v (works v hv)
  exact unblocked t tl (Finset.mem_filter.mpr ⟨hv,only⟩)

#print axioms failed
#print axioms charge
end Quad
end Formal384b.H11SinglePendant.Seven.Counter
