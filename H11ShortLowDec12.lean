module

public import H11MatchingDec12

@[expose] public section

namespace Formal384b.H11Reserve
open H11SinglePendant H11Rank
variable {n : Nat}

def Short (G : Graph n) (x : Fin n) : Prop :=
  G.degree x = 2 ∧ ∃ y, G.adj x y = true ∧ G.degree y ≤ 2

theorem eitherTwo (G : Graph n) (x : Fin n) (dx : G.degree x = 2) :
    Dual G x ∨ Short G x := by
  by_cases h : ∃ y, G.adj x y = true ∧ G.degree y ≤ 2
  · exact Or.inr ⟨dx,h⟩
  exact Or.inl ⟨dx,fun y e => by by_contra lo; exact h ⟨y,e,by omega⟩⟩

theorem highContact (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (a : Fin n) (da : G.degree a = 2) : ∃ s, 3 ≤ G.degree s ∧ G.adj a s = true := by
  by_contra no
  have empty : touches G {a} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨sh,x,hx,xs⟩ := Finset.mem_filter.mp hs
    rw [Finset.mem_singleton.mp hx] at xs
    exact no ⟨s,(memHigh G _).mp sh,xs⟩
  have cap := G.triangleValueCount_le_highCount_add_two
  apply bad
  apply (independentLow G {a} (by simpa using da) (by simp [G.loopless]) _).2
  rw [empty,Finset.card_empty,Finset.card_singleton]
  omega

theorem shortAdjacent (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (x y : Fin n) (sx : Short G x) (sy : Short G y) (ne : x ≠ y) :
    G.adj x y = true := by
  by_contra no
  obtain ⟨dx,a,xa,da⟩ := sx
  obtain ⟨dy,b,yb,db⟩ := sy
  let L : Finset (Fin n) := {x,y}
  have two : ∀ t ∈ L, G.degree t = 2 := by simp [L,dx,dy]
  have ind : ∀ t ∈ L, ∀ v ∈ L, G.adj t v ≠ true := by
    have h : G.adj x y = false := by simpa using no
    simp [L,G.loopless,h,G.symm y x]
  have budget := (contactBudget G L bad two ind).1
  have many := Finset.one_lt_card.mpr
    ⟨x,shortMem G L x a (by simp [L]) dx da xa,
      y,shortMem G L y b (by simp [L]) dy db yb,ne⟩
  omega

theorem uniqueLow (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (x y z : Fin n) (dx : G.degree x = 2)
    (dy : G.degree y ≤ 2) (dz : G.degree z ≤ 2)
    (xy : G.adj x y = true) (xz : G.adj x z = true) : y = z := by
  obtain ⟨s,sh,xs⟩ := highContact G bad x dx
  have sy : s ≠ y := by intro e; rw [e] at sh; omega
  have sz : s ≠ z := by intro e; rw [e] at sh; omega
  by_contra ne
  have := degreeAtLeastThree G x s y z sy sz ne xs xy xz
  omega

/-- In any counterexample, the set of degree-two vertices that touch
    another low vertex is empty, a singleton, or a single adjacent pair. -/
theorem shortShape (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (a b : Fin n) (da : G.degree a = 2) (db : G.degree b ≤ 2) (ab : G.adj a b = true)
    (x : Fin n) (dx : G.degree x = 2) : x = a ∨ x = b ∨ Dual G x := by
  by_cases eq : x = a
  · exact Or.inl eq
  rcases eitherTwo G x dx with du | sh
  · exact Or.inr (Or.inr du)
  have ax := shortAdjacent G bad a x ⟨da,b,ab,db⟩ sh (Ne.symm eq)
  exact Or.inr (Or.inl (uniqueLow G bad a x b da dx.le db ax ab))

/-- Merely having one degree-two site with a low neighbor forces
    the extremal odd value q=h+2 in any putative counterexample. -/
theorem shortParity (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (a : Fin n) (sa : Short G a) :
    triangleValueCount G = G.highCount + 2 ∧ G.highCount % 2 = 1 := by
  obtain ⟨da,b,ab,db⟩ := sa
  have extra := Finset.card_pos.mpr
    ⟨a,shortMem G {a} a b (Finset.mem_singleton_self _) da db ab⟩
  have two : ∀ t ∈ ({a} : Finset (Fin n)), G.degree t = 2 := by simpa using da
  have cost := costBound G {a} two
  have cap := G.triangleValueCount_le_highCount_add_two
  have no : ¬ 2*((triangleValueCount G + 1)/2) + (touches G {a}).card ≤
      G.highCount + 2 * ({a} : Finset (Fin n)).card + 1 :=
    fun slack => bad (independentLow G {a} two (by simp [G.loopless]) slack).2
  omega

#print axioms highContact
#print axioms shortShape
#print axioms shortParity
end Formal384b.H11Reserve
