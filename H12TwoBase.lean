module

public import H12TwoBudget

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn)
variable {n : Nat}

def neigh (G : Graph n) (x : Fin n) (U : Finset (Fin n)) :=
  U.filter (fun y => G.adj x y = true)

def avoid (G : Graph n) (x : Fin n) (U : Finset (Fin n)) :=
  U \ neigh G x U

theorem sizeNeigh (G : Graph n) (x : Fin n) (U : Finset (Fin n)) :
    (neigh G x U).card = degreeOn G U x := rfl

theorem sizeAvoid (G : Graph n) (x : Fin n) (U : Finset (Fin n)) :
    (avoid G x U).card = U.card - degreeOn G U x :=
  Finset.card_sdiff_of_subset (Finset.filter_subset _ _)

theorem memAvoid (G : Graph n) (x y : Fin n) (U : Finset (Fin n)) :
    y ∈ avoid G x U ↔ y ∈ U ∧ G.adj x y ≠ true := by
  simp [avoid,neigh]
  exact fun h => Or.inl h

theorem degBound (G : Graph n) (x : Fin n) (U : Finset (Fin n)) :
    degreeOn G U x ≤ U.card := Finset.card_filter_le _ _

theorem degInsert (G : Graph n) (x y : Fin n) (U : Finset (Fin n)) (off : y ∉ U) :
    degreeOn G (insert y U) x = (G.adj x y).toNat + degreeOn G U x := by
  unfold degreeOn
  rw [Finset.filter_insert]
  have z : y ∉ U.filter (fun t => G.adj x t = true) :=
    fun h => off (Finset.mem_filter.mp h).1
  cases h : G.adj x y <;> simp [Finset.card_insert_of_notMem z,Nat.add_comm]

theorem degErase (G : Graph n) (x : Fin n) (U : Finset (Fin n)) :
    degreeOn G (U.erase x) x = degreeOn G U x := by
  have eq : neigh G x (U.erase x) = neigh G x U := by
    ext y
    by_cases t : y = x
    · subst y; simp [neigh,G.loopless]
    · simp [neigh,t]
  exact congrArg Finset.card eq

theorem degUnion (G : Graph n) (x : Fin n) (A B : Finset (Fin n)) (h : Disjoint A B) :
    degreeOn G (A ∪ B) x = degreeOn G A x + degreeOn G B x := by
  unfold degreeOn
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem avoidIfZero (G : Graph n) (x : Fin n) (U B : Finset (Fin n))
    (sub : B ⊆ U) (zero : degreeOn G B x = 0) : B ⊆ avoid G x U := by
  intro y hy
  refine (memAvoid G x y U).mpr ⟨sub hy,?_⟩
  intro hit
  have pos : 0 < degreeOn G B x := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hit⟩⟩
  omega

/-- A failed four-choice either avoids all neighbors, or it contains
    a genuine unique neighbor and three genuine non-neighbors. -/
def missesFour (G : Graph n) (x : Fin n) (U : Finset (Fin n)) (c : Bool) :=
  (U.powersetCard 4).filter (fun B => c.toNat + degreeOn G B x < 2)

theorem fourBound (G : Graph n) (x : Fin n) (U : Finset (Fin n)) (eight : U.card = 8)
    (c : Bool) : (missesFour G x U c).card ≤ oneCost c (degreeOn G U x) := by
  let A := avoid G x U
  let N := neigh G x U
  let Z := A.powersetCard 4
  let F := fun y => (A.powersetCard 3).image (fun T => insert y T)
  let S := if c then ∅ else N.biUnion F
  have cov : missesFour G x U c ⊆ Z ∪ S := by
    intro B hb
    obtain ⟨pool,low⟩ := Finset.mem_filter.mp hb
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp pool
    by_cases z : degreeOn G B x = 0
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_powersetCard.mpr ⟨avoidIfZero G x U B sub z,sz⟩))
    have pos : 0 < (neigh G x B).card := Nat.pos_of_ne_zero z
    obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
    obtain ⟨yb,xy⟩ := Finset.mem_filter.mp hy
    have off : y ∉ B.erase y := Finset.notMem_erase y B
    have formula := degInsert G x y (B.erase y) off
    rw [Finset.insert_erase yb,xy] at formula
    have zero : degreeOn G (B.erase y) x = 0 := by
      change degreeOn G B x = 1 + _ at formula
      omega
    have c0 : c = false := by
      cases c
      · rfl
      · change 1 + _ < 2 at low
        omega
    apply Finset.mem_union.mpr
    right
    simp only [S,c0,Bool.false_eq_true,if_false]
    refine Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨sub yb,xy⟩,
      Finset.mem_image.mpr ⟨B.erase y,?_,Finset.insert_erase yb⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨avoidIfZero G x U _ ((Finset.erase_subset _ _).trans sub) zero,
      by rw [Finset.card_erase_of_mem yb,sz]⟩
  have a : A.card = 8 - degreeOn G U x := (sizeAvoid G x U).trans (by rw [eight])
  have cost : S.card ≤ if c then 0 else degreeOn G U x * (8-degreeOn G U x).choose 3 := by
    cases c with
    | true => simp [S]
    | false =>
      change (N.biUnion F).card ≤ degreeOn G U x * (8-degreeOn G U x).choose 3
      apply Finset.card_biUnion_le.trans
      have bound : ∀ y ∈ N, (F y).card ≤ (A.powersetCard 3).card :=
        fun _ _ => Finset.card_image_le
      refine (Finset.sum_le_sum bound).trans (le_of_eq ?_)
      simp [N,sizeNeigh,a]
  refine (Finset.card_le_card cov).trans ((Finset.card_union_le Z S).trans ?_)
  unfold oneCost
  rw [show Z.card = (8-degreeOn G U x).choose 4 by simp [Z,a]]
  exact Nat.add_le_add_left cost _

#print axioms Formal384b.H12Two.degUnion
#print axioms Formal384b.H12Two.fourBound
end Formal384b.H12Two
