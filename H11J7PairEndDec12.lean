module

public import H11J7PairDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven.Counter
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {B : Counter G}

namespace Pair

variable (P : B.Pair)

theorem threeX (P : B.Pair) : 3 ≤ B.X.card := by
  have d := P.extDegrees.1
  rw [B.degreeX] at d
  have one := bitLe G B.x B.y
  omega

theorem selectL : ∃ a ∈ B.N P.r, a ∈ B.X := by
  by_contra no
  have sub : B.X ⊆ B.N P.u := by
    intro t tx
    rcases Finset.mem_union.mp (P.coverX tx) with h | h
    · exact False.elim (no ⟨t,h,tx⟩)
    · exact h
  have cap := Finset.card_le_card sub
  have low := P.threeX
  rw [P.tight.2.1] at cap
  omega

theorem zKept (off : G.adj P.z B.s ≠ true) : G.adj P.z B.y = true := by
  rcases B.exposed _ P.zj off with zx | zy | zr
  · exact False.elim (P.zx zx)
  · exact B.hitY _ zy
  · exact False.elim (P.zAway zr)

theorem joined (P : B.Pair) (edge : G.adj B.x B.y = true) (three : G.trianglesAt P.r = 3) : False := by
  obtain ⟨a,ar,ax⟩ := P.selectL
  have pair : Link.Complete G (B.N P.r) := by
    have eq := B.rankR P.r P.rr
    rw [P.tight.1] at eq
    apply completeOfFull
    rw [P.tight.1]
    omega
  let K : Finset (Fin n) := {B.y,P.u,a}
  have yk : B.y ∈ K := by simp [K]
  have uk : P.u ∈ K := by simp [K]
  have ak : a ∈ K := by simp [K]
  have aj := B.nj _ ar
  have uj := B.rj P.ur
  have sub : K ⊆ B.F.U := by
    intro z hz
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact B.yu
    · exact B.ju uj
    · exact B.ju aj
  have fk : B.f ∉ K := by
    simp [K,B.yf.symm,(edgeNe G (B.hitF _ uj)).symm,(edgeNe G (B.hitF _ aj)).symm]
  have ya : B.y ≠ a := fun h => B.outY (h.symm ▸ aj)
  obtain ⟨t,tj,om,ns,none⟩ := B.failure K sub Finset.card_le_three fk
    (B.pairSecure _ _ _ _ yk ak ya edge (Finset.mem_filter.mp ax).2) (Or.inl yk)
  rw [P.tight.2.2] at tj
  rcases Finset.mem_insert.mp tj with tz | tr
  · subst t
    exact none _ yk (P.zKept ns)
  rcases Finset.mem_union.mp tr with lr | lu
  · rcases Finset.mem_insert.mp lr with eq | tn
    · subst t
      exact none a ak (Finset.mem_filter.mp ar).2
    · exact none a ak (pair t tn a ar (fun h => om (h.symm ▸ ak)))
  · rcases Finset.mem_insert.mp lu with eq | tn
    · subst t
      exact om uk
    · exact none _ uk ((G.symm _ _).trans (Finset.mem_filter.mp tn).2)

theorem noEdge (P : B.Pair) (edge : G.adj B.x B.y ≠ true) : False := by
  obtain ⟨dx,dy⟩ := P.extDegrees
  rw [B.degreeX,bitOff _ _ _ edge] at dx
  rw [B.degreeY,bitOff _ _ _ edge] at dy
  have allX : B.X = B.N P.r ∪ B.N P.u := Finset.eq_of_subset_of_card_le P.coverX (by
    have cap := Finset.card_union_le (B.N P.r) (B.N P.u)
    rw [P.tight.1,P.tight.2.1] at cap
    omega)
  have subY : B.Y ⊆ B.J \ B.R := by
    intro t ty
    exact Finset.mem_sdiff.mpr ⟨B.nj _ ty,
      fun h => B.rm _ h (Finset.mem_union.mpr (Or.inr ty))⟩
  have few : ((B.J \ B.R) \ B.Y).card ≤ 1 := by
    have two : B.R.card = 2 := by rw [P.eq]; simp [P.ru]
    rw [Finset.card_sdiff_of_subset subY,Finset.card_sdiff_of_subset B.rj,
        show B.J.card = 7 from B.seven,two]
    omega
  have pick (L : Finset (Fin n)) (small : L ⊆ B.X) (two : L.card = 2) :
      ∃ a ∈ L, ∀ t ∈ L, t ∉ B.Y → t = a := by
    by_cases bad : ∃ a ∈ L, a ∉ B.Y
    · obtain ⟨a,al,ay⟩ := bad
      have inside (t : Fin n) (tl : t ∈ L) (ty : t ∉ B.Y) : t ∈ (B.J \ B.R) \ B.Y :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨B.nj _ (small tl),
          fun h => B.rm _ h (Finset.mem_union.mpr (Or.inl (small tl)))⟩,ty⟩
      exact ⟨a,al,fun t tl ty => Finset.card_le_one.mp few t (inside t tl ty) a (inside a al ay)⟩
    · obtain ⟨a,al⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
      exact ⟨a,al,fun t tl ty => False.elim (bad ⟨t,tl,ty⟩)⟩
  have left : B.N P.r ⊆ B.X := by rw [allX]; exact Finset.subset_union_left
  have right : B.N P.u ⊆ B.X := by rw [allX]; exact Finset.subset_union_right
  obtain ⟨a,ar,ca⟩ := pick _ left P.tight.1
  obtain ⟨b,bu,cb⟩ := pick _ right P.tight.2.1
  have ab : a ≠ b := by
    intro eq
    subst b
    exact Finset.disjoint_left.mp P.dis (Finset.mem_insert.mpr (Or.inr ar))
      (Finset.mem_insert.mpr (Or.inr bu))
  let K : Finset (Fin n) := {B.y,a,b}
  have yk : B.y ∈ K := by simp [K]
  have ak : a ∈ K := by simp [K]
  have bk : b ∈ K := by simp [K]
  have sub : K ⊆ B.F.U := by
    intro z hz
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact B.yu
    · exact B.ju (B.nj _ ar)
    · exact B.ju (B.nj _ bu)
  have fk : B.f ∉ K := by
    simp [K,B.yf.symm,(edgeNe G (B.hitF _ (B.nj _ ar))).symm,
      (edgeNe G (B.hitF _ (B.nj _ bu))).symm]
  obtain ⟨t,tj,om,ns,none⟩ := B.failure K sub Finset.card_le_three fk
    (B.pairSecure _ _ _ _ ak bk ab (Finset.mem_filter.mp (left ar)).2
      (Finset.mem_filter.mp (right bu)).2) (Or.inl yk)
  have ty : t ∉ B.Y := fun h => none _ yk (B.hitY _ h)
  rw [P.tight.2.2] at tj
  rcases Finset.mem_insert.mp tj with tz | tr
  · subst t
    exact none _ yk (P.zKept ns)
  rcases Finset.mem_union.mp tr with lr | lu
  · rcases Finset.mem_insert.mp lr with eq | tn
    · subst t
      exact none a ak (Finset.mem_filter.mp ar).2
    · exact om ((ca t tn ty).symm ▸ ak)
  · rcases Finset.mem_insert.mp lu with eq | tn
    · subst t
      exact none b bk (Finset.mem_filter.mp bu).2
    · exact om ((cb t tn ty).symm ▸ bk)

theorem eliminate (P : B.Pair) : False := by
  by_cases e : G.adj B.x B.y = true
  · obtain ⟨a,b⟩ := B.cubic P.r (B.ju (B.rj P.rr)) P.cr
    obtain ⟨c,d⟩ := B.cubic P.u (B.ju (B.rj P.ur)) P.cu
    have ne := B.diff P.r P.u (B.ju (B.rj P.rr)) (B.ju (B.rj P.ur)) P.ru
    by_cases eq : G.trianglesAt P.r = 3
    · exact P.joined e eq
    · exact P.reverse.joined e (show G.trianglesAt P.u = 3 by omega)
  · exact P.noEdge e

end Pair

theorem threeBare (B : Counter G) : 3 ≤ B.R.card := by
  have two := B.manyR
  by_contra small
  obtain ⟨C,⟨P⟩⟩ := B.orientPair (by omega)
  exact P.eliminate

#print axioms Pair.eliminate
#print axioms threeBare
end Formal384b.H11SinglePendant.Seven.Counter
