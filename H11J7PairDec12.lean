module

public import H11J7TestsDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven
open H11Rank Cycle
variable {n : Nat} {G : Graph n}

namespace Counter
variable (B : Counter G)

theorem spare (r u : Fin n) (ru : r ≠ u) (eq : B.R = {r,u}) :
    ∃ z ∈ B.J, z ∉ B.row r ∪ B.row u ∧ (z ∉ B.X ∨ z ∉ B.Y) := by
  have rj := B.rj (show r ∈ B.R by rw [eq]; simp)
  have uj := B.rj (show u ∈ B.R by rw [eq]; simp)
  let K : Finset (Fin n) := {B.x,B.y,r,u}
  have xk : B.x ∈ K := by simp [K]
  have yk : B.y ∈ K := by simp [K]
  have rk : r ∈ K := by simp [K]
  have uk : u ∈ K := by simp [K]
  have sub : K ⊆ B.F.U := by
    intro z hz
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact B.xu
    · exact B.yu
    · exact B.ju rj
    · exact B.ju uj
  have cf := B.pairSecure K B.f r u rk uk ru (Finset.mem_filter.mp rj).2 (Finset.mem_filter.mp uj).2
  by_contra fail
  apply B.test K sub Finset.card_le_four cf (Or.inl xk) (Or.inl yk)
  intro z zj om
  have notR : z ∉ B.R := by
    rw [eq]
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact om rk
    · exact om uk
  have ext : ∃ t, t ∉ B.J ∧ G.adj z t = true ∧ (t = B.s ∨ t ∈ K) := by
    by_cases zs : G.adj z B.s = true
    · exact ⟨B.s,fun h => B.F.hubOut (B.ju h),zs,Or.inl rfl⟩
    rcases B.exposed z zj zs with zx | zy | zr
    · exact ⟨B.x,B.outX,B.hitX z zx,Or.inr xk⟩
    · exact ⟨B.y,B.outY,B.hitY z zy,Or.inr yk⟩
    · exact False.elim (notR zr)
  obtain ⟨t,toff,zt,tkeep⟩ := ext
  have fromRow (v : Fin n) (vj : v ∈ B.J) (vk : v ∈ K) (mem : z ∈ B.row v) :
      Guards G B.s K z := by
    rcases Finset.mem_insert.mp mem with e | zv
    · subst z
      exact False.elim (om vk)
    · exact ⟨t,v,fun h => toff (h.symm ▸ vj),zt,(G.symm _ _).trans (Finset.mem_filter.mp zv).2,
        tkeep,Or.inr vk⟩
  by_cases close : z ∈ B.row r ∪ B.row u
  · exact (Finset.mem_union.mp close).elim (fromRow r rj rk) (fromRow u uj uk)
  have zx : z ∈ B.X := by
    by_contra bad
    exact fail ⟨z,zj,close,Or.inl bad⟩
  have zy : z ∈ B.Y := by
    by_contra bad
    exact fail ⟨z,zj,close,Or.inr bad⟩
  exact ⟨B.x,B.y,B.xy,B.hitX z zx,B.hitY z zy,Or.inr xk,Or.inr yk⟩

structure Pair (B : Counter G) where
  r : Fin n
  u : Fin n
  z : Fin n
  ru : r ≠ u
  eq : B.R = {r,u}
  zj : z ∈ B.J
  zo : z ∉ B.row r ∪ B.row u
  zx : z ∉ B.X

theorem orientPair (two : B.R.card = 2) : ∃ C : Counter G, Nonempty (Pair C) := by
  obtain ⟨r,u,ru,eq⟩ := Finset.card_eq_two.mp two
  obtain ⟨z,zj,zo,off⟩ := B.spare r u ru eq
  rcases off with zx | zy
  · exact ⟨B,⟨r,u,z,ru,eq,zj,zo,zx⟩⟩
  · exact ⟨B.flip,⟨r,u,z,ru,B.flipR.trans eq,zj,zo,zy⟩⟩

namespace Pair
variable {B : Counter G} (P : B.Pair)

theorem rr : P.r ∈ B.R := by rw [P.eq]; simp
theorem ur : P.u ∈ B.R := by rw [P.eq]; simp

def reverse : B.Pair where
  r := P.u
  u := P.r
  z := P.z
  ru := P.ru.symm
  eq := by rw [P.eq,Finset.pair_comm]
  zj := P.zj
  zo := by rw [Finset.union_comm]; exact P.zo
  zx := P.zx

theorem zAway : P.z ∉ B.R := by
  rw [P.eq]
  intro h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  apply P.zo
  rcases h with h | h
  · rw [h]
    exact Finset.mem_union.mpr (Or.inl (B.selfRow _))
  · rw [h]
    exact Finset.mem_union.mpr (Or.inr (B.selfRow _))

theorem dis : Disjoint (B.row P.r) (B.row P.u) :=
  B.rowDisjoint _ _ P.eq (B.rj P.rr)

theorem tight : (B.N P.r).card = 2 ∧ (B.N P.u).card = 2 ∧
    B.J = insert P.z (B.row P.r ∪ B.row P.u) := by
  have sub : insert P.z (B.row P.r ∪ B.row P.u) ⊆ B.J :=
    Finset.insert_subset_iff.mpr ⟨P.zj,Finset.union_subset (B.rowIn _ (B.rj P.rr))
      (B.rowIn _ (B.rj P.ur))⟩
  have count := Finset.card_le_card sub
  have size : B.J.card = 7 := B.seven
  have a := B.twoR _ P.rr
  have b := B.twoR _ P.ur
  rw [Finset.card_insert_of_notMem P.zo,Finset.card_union_of_disjoint P.dis,B.rowSize,B.rowSize,size] at count
  refine ⟨by omega,by omega,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le sub
  rw [Finset.card_insert_of_notMem P.zo,Finset.card_union_of_disjoint P.dis,B.rowSize,B.rowSize,size]
  omega

theorem cr : degreeOn G B.H P.r = 3 := by rw [B.degreeR _ P.rr,P.tight.1]
theorem cu : degreeOn G B.H P.u = 3 := by rw [B.degreeR _ P.ur,P.tight.2.1]

theorem extDegrees (P : B.Pair) : 4 ≤ degreeOn G B.H B.x ∧ 4 ≤ degreeOn G B.H B.y := by
  have gap (t : Fin n) (tu : t ∈ B.F.U) (tj : t ∉ B.J) : 4 ≤ degreeOn G B.H t :=
    (B.twoSlots P.r P.u t (B.ju (B.rj P.rr)) (B.ju (B.rj P.ur)) tu P.ru
      (fun h => tj (h.symm ▸ B.rj P.rr)) (fun h => tj (h.symm ▸ B.rj P.ur)) P.cr P.cu).2
  exact ⟨gap _ B.xu B.outX,gap _ B.yu B.outY⟩

theorem coverX : B.X ⊆ B.N P.r ∪ B.N P.u := by
  intro t tx
  have tj := B.nj _ tx
  have away : t ∉ B.R := fun h => B.rm _ h (Finset.mem_union.mpr (Or.inl tx))
  rw [P.tight.2.2] at tj
  rcases Finset.mem_insert.mp tj with tz | tr
  · subst t
    exact False.elim (P.zx tx)
  rcases Finset.mem_union.mp tr with hr | hu
  · rcases Finset.mem_insert.mp hr with eq | e
    · subst t
      exact False.elim (away P.rr)
    · exact Finset.mem_union.mpr (Or.inl e)
  · rcases Finset.mem_insert.mp hu with eq | e
    · subst t
      exact False.elim (away P.ur)
    · exact Finset.mem_union.mpr (Or.inr e)

#print axioms tight
#print axioms coverX
end Pair
#print axioms orientPair
end Counter
end Formal384b.H11SinglePendant.Seven
