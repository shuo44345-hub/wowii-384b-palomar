module

public import HEvenSameCoreDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B X K : Nodes n} {a c u v : Fin n}

theorem middleInfo {w : Fin n} (h : w ∈ middle A a c u v) :
    w ∈ A ∧ w ≠ a ∧ w ≠ c ∧ w ≠ u ∧ w ≠ v := by
  simpa [middle] using h

theorem degreeSingle (G : Graph n) (y x : Fin n) : degreeOn G {x} y = bit G y x := by
  unfold degreeOn
  rw [Finset.card_filter]
  simp [bit]

theorem degreePair (G : Graph n) (y : Fin n) (ne : a ≠ c) :
    degreeOn G {a,c} y = bit G y a + bit G y c := by
  rw [degreeAdd G {c} a y (by simp [ne]),degreeSingle]

theorem degreeTriple (G : Graph n) (y : Fin n) (ac : a ≠ c) (au : a ≠ u) (cu : c ≠ u) :
    degreeOn G {a,c,u} y = bit G y a + (bit G y c + bit G y u) := by
  rw [degreeAdd G {c,u} a y (by simp [ac,au]),degreePair G y cu]

namespace Same
variable (S : Same m G A B a c u v)
include S

theorem threeB (y : Fin n) (yb : y ∈ B) : 3 ≤ off G B y := by
  have d := S.C.swap.safe y yb
  by_contra low
  have f : y ∈ fragile G B := Finset.mem_filter.mpr ⟨yb,by omega⟩
  rw [Finset.card_eq_zero.mp S.none] at f
  exact Finset.notMem_empty _ f

theorem noTrial (xa : X ⊆ A) (kb : K ⊆ B) (more : K.card < X.card)
    (left : ∀ x ∈ X, 2 ≤ off G (X ∪ (B \ K)) x)
    (right : ∀ y ∈ B, y ∉ K →
      degreeOn G X y + 2 ≤ off G B y + degreeOn G K y) : False := by
  have dis : Disjoint X (B \ K) := S.C.apart.mono xa Finset.sdiff_subset
  have sub : X ∪ (B \ K) ⊆ A ∪ B := Finset.union_subset_union xa Finset.sdiff_subset
  have cap := S.C.small _ sub (by
    intro y hy
    rcases Finset.mem_union.mp hy with yx | h
    · exact left y yx
    obtain ⟨yb,yo⟩ := Finset.mem_sdiff.mp h
    have le := right y yb yo
    have eq := degreeOff G (X ∪ (B \ K)) y
    rw [degreeSum G _ _ dis] at eq
    have eq' := degreeOff G B y
    have split := degreeSum G K (B \ K) Finset.disjoint_sdiff y
    rw [Finset.union_sdiff_of_subset kb] at split
    omega)
  have le := Finset.card_le_card kb
  rw [Finset.card_union_of_disjoint dis,Finset.card_sdiff_of_subset kb,S.C.swap.size] at cap
  rw [S.C.swap.size] at le
  omega

theorem mateGuard (xa : X ⊆ A) {i j z : Fin n} (ja : j ∈ A) (jx : j ∉ X)
    (ij : G.adj i j = true) (zk : z ∈ K) (zb : z ∈ B) (iz : G.adj i z = true) :
    2 ≤ off G (X ∪ (B \ K)) i := by
  have jz : j ≠ z := by intro e; subst z; exact S.C.outside ja zb
  have two : ({j,z} : Nodes n).card = 2 := by simp [jz]
  apply twoOff two
  · intro t ht inT
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (Finset.mem_union.mp inT).elim jx (fun h => S.C.outside ja (Finset.mem_sdiff.mp h).1)
    · exact (Finset.mem_union.mp inT).elim (fun h => S.C.outside (xa h) zb)
        (fun h => (Finset.mem_sdiff.mp h).2 zk)
  · intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ij
    · exact iz

/-- A shared cross neighbor would pay both fragile vertices. -/
theorem separate : Disjoint (nbr G B a) (nbr G B c) := by
  apply Finset.disjoint_left.mpr
  intro h ha hc
  have hb := (Finset.mem_filter.mp ha).1
  have xa : ({a,c} : Nodes n) ⊆ A := Finset.insert_subset S.aa (Finset.singleton_subset_iff.mpr S.ca)
  have kb : ({h} : Nodes n) ⊆ B := Finset.singleton_subset_iff.mpr hb
  apply S.noTrial xa kb (by simp [S.ac])
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact S.mateGuard xa S.ua (by simp [S.auNe.symm,S.cuNe.symm]) S.au
        (Finset.mem_singleton_self h) hb (Finset.mem_filter.mp ha).2
    · exact S.mateGuard xa S.va (by simp [S.avNe.symm,S.cvNe.symm]) S.cv
        (Finset.mem_singleton_self h) hb (Finset.mem_filter.mp hc).2
  · intro y yb yo
    rw [degreePair G y S.ac,degreeSingle]
    have d := S.threeB y yb
    have le := bitLe G y c
    by_cases edge : G.adj y a = true
    · have yp : y ∈ nbr G B a := Finset.mem_filter.mpr ⟨yb,(G.symm _ _).trans edge⟩
      have yh : y ≠ h := fun e => yo (Finset.mem_singleton.mpr e)
      rw [bitBy _ _ _ (S.topEdge yp ha yh),bitBy _ _ _ edge]
      omega
    · rw [bitOff _ _ _ edge]
      omega

end Same
#print axioms Same.noTrial
#print axioms Same.separate
end Formal384b.H11Strict.Even
