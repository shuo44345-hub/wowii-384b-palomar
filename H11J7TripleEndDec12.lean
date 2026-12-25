module

public import H11J7TripleSetupDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven.Counter
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {B : Counter G}

def remote (B : Counter G) := B.R.filter (fun t => Disjoint (B.N t) B.X)
def pool (B : Counter G) := B.J \ B.X

namespace Triple
variable (P : B.Triple)

theorem memY : P.b ∈ B.Y := by rw [P.all]; simp
theorem bj : P.b ∈ B.J := B.nj _ P.memY
theorem sub (P : B.Triple) : B.X ⊆ B.Y := by rw [P.all]; exact Finset.subset_insert _ _
theorem five (P : B.Triple) : B.pool.card = 5 := by
  unfold pool
  rw [Finset.card_sdiff_of_subset (B.nj _),show B.J.card = 7 from B.seven,P.two]

theorem gap (P : B.Triple) (w : Fin n) (wp : w ∈ B.pool) :
    ∃ t ∈ B.remote, w ∉ B.row t := by
  let K := insert w B.X
  have xk : B.X ⊆ K := Finset.subset_insert _ _
  have wk : w ∈ K := Finset.mem_insert_self _ _
  have kj : K ⊆ B.J := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp wp).1,B.nj _⟩
  have size : K.card ≤ 3 := (Finset.card_insert_le _ _).trans (by rw [P.two])
  have fx : B.secure K B.x := B.setSecure _ _ _ xk P.two.ge
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have fy : B.secure K B.y := B.setSecure _ _ _ xk P.two.ge
    (fun _ hx => (Finset.mem_filter.mp (P.sub hx)).2)
  obtain ⟨t,tj,om,ns,none⟩ := B.failure K (Finset.Subset.trans kj B.ju)
    size (fun h => B.outF (kj h)) fx fy
  have tr : t ∈ B.R := by
    rcases B.exposed t tj ns with tx | ty | tr
    · exact False.elim (om (xk tx))
    · rw [P.all] at ty
      rcases Finset.mem_insert.mp ty with eq | tx
      · subst t
        obtain ⟨z,zx,bz⟩ := P.hit
        exact False.elim (none z (xk zx) bz)
      · exact False.elim (om (xk tx))
    · exact tr
  have dj : Disjoint (B.N t) B.X := Finset.disjoint_left.mpr
    (fun z zn zx => none z (xk zx) (Finset.mem_filter.mp zn).2)
  exact ⟨t,Finset.mem_filter.mpr ⟨tr,dj⟩,
    B.offRow t w (fun eq => om (eq.symm ▸ wk)) (none w wk)⟩

theorem remoteFour (P : B.Triple) : 4 ≤ B.remote.card := by
  have cost (t : Fin n) (td : t ∈ B.remote) :
      (B.pool \ B.row t).card ≤ 1 + (if (B.N t).card = 2 then 1 else 0) := by
    obtain ⟨tr,dj⟩ := Finset.mem_filter.mp td
    have sub : B.row t ⊆ B.pool := by
      intro z hz
      refine Finset.mem_sdiff.mpr ⟨B.rowIn _ (B.rj tr) hz,?_⟩
      rcases Finset.mem_insert.mp hz with eq | zn
      · subst z
        exact fun h => B.rm t tr (B.xm h)
      · exact Finset.disjoint_left.mp dj zn
    rw [Finset.card_sdiff_of_subset sub,P.five,B.rowSize]
    have low := B.twoR _ tr
    split <;> omega
  have total := Finset.sum_le_sum cost
  rw [Finset.sum_add_distrib,constantCount,weightedCount] at total
  have few : (B.remote.filter (fun t => (B.N t).card = 2)).card ≤ 1 := by
    apply Nat.le_trans _ (B.oneLow P.two)
    apply Finset.card_le_card
    intro t ht
    obtain ⟨td,d⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp td).1,d⟩
  by_contra small
  obtain ⟨w,wp,safe⟩ := escapes B.pool B.remote (fun t => B.pool \ B.row t)
    (by rw [P.five]; omega)
  obtain ⟨t,td,miss⟩ := P.gap w wp
  exact safe t td (Finset.mem_sdiff.mpr ⟨wp,miss⟩)

theorem exhausted (P : B.Triple) : B.J \ B.M = B.remote ∧ B.remote.card = 4 := by
  have sub : B.remote ⊆ B.J \ B.M := by
    intro t td
    have tr := (Finset.mem_filter.mp td).1
    exact Finset.mem_sdiff.mpr ⟨B.rj tr,B.rm _ tr⟩
  have four : (B.J \ B.M).card = 4 := by
    rw [Finset.card_sdiff_of_subset B.mj,show B.J.card = 7 from B.seven,P.m]
  have eq := Finset.eq_of_subset_of_card_le sub (four.le.trans P.remoteFour)
  exact ⟨eq.symm,by rw [eq,four]⟩

theorem missedB (t : Fin n) (td : t ∈ B.remote) (miss : G.adj t P.b ≠ true) :
    (B.N t).card = 2 := by
  obtain ⟨tr,dj⟩ := Finset.mem_filter.mp td
  have sub : B.row t ⊆ B.remote := by
    rw [← P.exhausted.1]
    intro z hz
    refine Finset.mem_sdiff.mpr ⟨B.rowIn _ (B.rj tr) hz,?_⟩
    rcases Finset.mem_insert.mp hz with eq | zn
    · subst z
      exact B.rm _ tr
    intro zm
    rcases Finset.mem_union.mp zm with zx | zy
    · exact Finset.disjoint_left.mp dj zn zx
    · rw [P.all] at zy
      rcases Finset.mem_insert.mp zy with eq | zx
      · subst z
        exact miss (Finset.mem_filter.mp zn).2
      · exact Finset.disjoint_left.mp dj zn zx
  obtain ⟨u,ur,ut,no⟩ := B.uncovered t (B.rj tr)
  have ud : u ∈ B.remote := by
    rw [← P.exhausted.1]
    exact Finset.mem_sdiff.mpr ⟨B.rj ur,B.rm _ ur⟩
  have notOn := B.offRow t u ut.symm (fun e => no ((G.symm _ _).trans e))
  have lt := Finset.card_lt_card (show B.row t ⊂ B.remote from ⟨sub,fun h => notOn (h ud)⟩)
  rw [B.rowSize,P.exhausted.2] at lt
  have two := B.twoR _ tr
  omega

theorem eliminate (P : B.Triple) : False := by
  let L := B.R.filter (fun t => (B.N t).card = 2)
  let K := insert B.x (insert P.b L)
  have xk : B.x ∈ K := Finset.mem_insert_self _ _
  have bk : P.b ∈ K := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self _ _))
  have lk : L ⊆ K := Finset.Subset.trans (Finset.subset_insert P.b L) (Finset.subset_insert _ _)
  have lj : L ⊆ B.J := fun _ h => B.rj (Finset.mem_filter.mp h).1
  have sub : K ⊆ B.F.U := Finset.insert_subset_iff.mpr ⟨B.xu,
    Finset.insert_subset_iff.mpr ⟨B.ju P.bj,Finset.Subset.trans lj B.ju⟩⟩
  have small : K.card ≤ 3 := by
    have q : L.card ≤ 1 := B.oneLow P.two
    have a := Finset.card_insert_le P.b L
    have b := Finset.card_insert_le B.x (insert P.b L)
    unfold K
    omega
  have fk : B.f ∉ K := by
    intro h
    rcases Finset.mem_insert.mp h with fx | rest
    · exact B.xf fx.symm
    rcases Finset.mem_insert.mp rest with fb | fl
    · exact B.outF (fb.symm ▸ P.bj)
    · exact B.outF (lj fl)
  have gy := B.pairSecure K B.y _ _ xk bk (fun e => B.outX (e.symm ▸ P.bj))
    ((G.symm _ _).trans (B.smallX P.two).1) (Finset.mem_filter.mp P.memY).2
  obtain ⟨t,tj,om,_,none⟩ := B.failure K sub small fk (Or.inl xk) gy
  have td : t ∈ B.remote := by
    rw [← P.exhausted.1]
    refine Finset.mem_sdiff.mpr ⟨tj,?_⟩
    have tx : t ∉ B.X := fun h => none _ xk (B.hitX _ h)
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact tx h
    · rw [P.all] at h
      rcases Finset.mem_insert.mp h with e | h
      · exact om (e.symm ▸ bk)
      · exact tx h
  exact om (lk (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp td).1,P.missedB t td (none _ bk)⟩))

#print axioms remoteFour
#print axioms eliminate
end Triple
end Formal384b.H11SinglePendant.Seven.Counter
