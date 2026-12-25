module

public import H11J7ListsDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven.Counter
open H11Rank Cycle
variable {n : Nat} {G : Graph n} (B : Counter G)

def secure (K : Finset (Fin n)) (z : Fin n) := z ∈ K ∨ Guards G B.s K z

theorem pairSecure (K : Finset (Fin n)) (z a b : Fin n)
    (ak : a ∈ K) (bk : b ∈ K) (ab : a ≠ b)
    (za : G.adj z a = true) (zb : G.adj z b = true) : B.secure K z :=
  Or.inr ⟨a,b,ab,za,zb,Or.inr ak,Or.inr bk⟩

theorem setSecure (K L : Finset (Fin n)) (z : Fin n)
    (lk : L ⊆ K) (two : 2 ≤ L.card) (good : ∀ a ∈ L, G.adj z a = true) : B.secure K z :=
  Or.inr (collectedGuards B.F z K L two (fun a h => ⟨good a h,Or.inr (lk h)⟩))

theorem test (K : Finset (Fin n)) (sub : K ⊆ B.F.U) (small : K.card ≤ 4)
    (cf : B.secure K B.f) (cx : B.secure K B.x) (cy : B.secure K B.y)
    (rim : ∀ t ∈ B.J, t ∉ K → Guards G B.s K t) : False := by
  obtain ⟨L,kl,lu,four⟩ := Finset.exists_subsuperset_card_eq sub small (by rw [B.F.ten]; decide)
  apply B.no
  apply originalOfFourKeepers B.F L lu four
  intro t tu om
  have out : t ∉ K := fun h => om (kl h)
  apply enlargeGuards G _ _ _ _ kl
  rcases B.cover t tu with tf | tx | ty | tj
  · subst t
    exact cf.resolve_left out
  · subst t
    exact cx.resolve_left out
  · subst t
    exact cy.resolve_left out
  · exact rim t tj out

theorem failure (K : Finset (Fin n)) (sub : K ⊆ B.F.U) (small : K.card ≤ 3) (off : B.f ∉ K)
    (cx : B.secure K B.x) (cy : B.secure K B.y) :
    ∃ t ∈ B.J, t ∉ K ∧ G.adj t B.s ≠ true ∧ ∀ z ∈ K, G.adj t z ≠ true := by
  let L := insert B.f K
  have fk : B.f ∈ L := Finset.mem_insert_self _ _
  have kl : K ⊆ L := Finset.subset_insert _ _
  have sz : L.card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  have lu : L ⊆ B.F.U := Finset.insert_subset_iff.mpr ⟨B.fu,sub⟩
  have grow (x : Fin n) (cx : B.secure K x) : B.secure L x :=
    Or.imp (fun h => kl h) (enlargeGuards G _ _ _ _ kl) cx
  by_contra no
  apply B.test L lu sz (Or.inl fk) (grow _ cx) (grow _ cy)
  intro t tj out
  have om : t ∉ K := fun h => out (kl h)
  have tf := B.hitF _ tj
  by_cases paid : G.adj t B.s = true
  · have ne : B.f ≠ B.s := fun e => B.F.hubOut (by change B.s ∈ B.F.U; rw [← e]; exact B.fu)
    exact ⟨B.f,B.s,ne,tf,paid,Or.inr fk,Or.inl rfl⟩
  by_contra bad
  apply no ⟨t,tj,om,paid,?_⟩
  intro z zk tz
  have fz : B.f ≠ z := fun h => off (h.symm ▸ zk)
  exact bad ⟨B.f,z,fz,tf,tz,Or.inr fk,Or.inr (kl zk)⟩

theorem uncovered (a : Fin n) (aj : a ∈ B.J) :
    ∃ t ∈ B.R, t ≠ a ∧ G.adj t a ≠ true := by
  let K : Finset (Fin n) := {B.x,B.y,a}
  have sub : K ⊆ B.F.U := by
    intro z hz
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact B.xu
    · exact B.yu
    · exact B.ju aj
  have fa : B.f ≠ a := fun h => B.outF (h.symm ▸ aj)
  have fk : B.f ∉ K := by simp [K,B.xf.symm,B.yf.symm,fa]
  obtain ⟨t,tj,om,unpaid,none⟩ := B.failure K sub Finset.card_le_three fk
    (Or.inl (by simp [K])) (Or.inl (by simp [K]))
  have away : t ∉ B.M := by
    intro h
    rcases Finset.mem_union.mp h with tx | ty
    · exact none B.x (by simp [K]) (B.hitX t tx)
    · exact none B.y (by simp [K]) (B.hitY t ty)
  exact ⟨t,Finset.mem_filter.mpr ⟨tj,away,unpaid⟩,
    fun h => om (by rw [h]; simp [K]),none a (by simp [K])⟩

theorem manyR : 2 ≤ B.R.card := by
  obtain ⟨a,aj⟩ := Finset.card_pos.mp (show 0 < B.J.card by rw [show B.J.card = 7 from B.seven]; decide)
  obtain ⟨t,tr,_⟩ := B.uncovered a aj
  obtain ⟨z,zr,zt,_⟩ := B.uncovered t (B.rj tr)
  exact Finset.one_lt_card.mpr ⟨z,zr,t,tr,zt⟩

def row (t : Fin n) := insert t (B.N t)

theorem selfRow (t : Fin n) : t ∈ B.row t := Finset.mem_insert_self _ _

theorem rowSize (t : Fin n) : (B.row t).card = (B.N t).card + 1 :=
  Finset.card_insert_of_notMem (fun h => edgeNe G (Finset.mem_filter.mp h).2 rfl)

theorem rowIn (t : Fin n) (tj : t ∈ B.J) : B.row t ⊆ B.J :=
  Finset.insert_subset_iff.mpr ⟨tj,B.nj t⟩

theorem offRow (t u : Fin n) (tu : t ≠ u) (off : G.adj t u ≠ true) : u ∉ B.row t := by
  intro h
  rcases Finset.mem_insert.mp h with eq | ne
  · exact tu eq.symm
  · exact off (Finset.mem_filter.mp ne).2

theorem rowDisjoint (r u : Fin n) (two : B.R = {r,u}) (rj : r ∈ B.J) :
    Disjoint (B.row r) (B.row u) := by
  apply Finset.disjoint_left.mpr
  intro z zr zu
  obtain ⟨t,tr,tz,no⟩ := B.uncovered z (B.rowIn r rj zr)
  rw [two] at tr
  simp only [Finset.mem_insert,Finset.mem_singleton] at tr
  rcases tr with rfl | rfl
  · exact B.offRow _ _ tz no zr
  · exact B.offRow _ _ tz no zu

#print axioms failure
#print axioms uncovered
#print axioms rowDisjoint
end Formal384b.H11SinglePendant.Seven.Counter
