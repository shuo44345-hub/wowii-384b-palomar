module

public import HEvenFocusDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {a b x z : Fin n}

theorem shrink (G : Graph n) {S T : Nodes n} (sub : S ⊆ T) (u : Fin n) :
    off G T u ≤ off G S u := by
  apply degreeMono
  intro y hy
  obtain ⟨un,neg⟩ := Finset.mem_sdiff.mp hy
  exact Finset.mem_sdiff.mpr ⟨un,fun h => neg (sub h)⟩

namespace Duo
variable (D : Duo m G A B a b)
include D

theorem noLeaves : a ∉ leaves G B a b := fun h =>
  D.C.outside D.aa (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2

theorem independent (lim : edgeCount G (B.erase b) + 1 = (B.erase b).card) :
    edgeCount G (insert a (leaves G B a b)) = 0 ∧
      (insert a (leaves G B a b)).card = m-2 := by
  have zero : degreeOn G (leaves G B a b) a = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hl,e⟩ := Finset.mem_filter.mp hy
    obtain ⟨ne,out⟩ := Finset.mem_sdiff.mp hl
    exact out (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ne).2,e⟩)
  have silent : edgeCount G (leaves G B a b) = 0 := (D.centersOff.atLimit lim).1
  have size : (leaves G B a b).card + 2 = (B.erase b).card := D.centersOff.size
  rw [edgeInsert G _ a D.noLeaves,Finset.card_insert_of_notMem D.noLeaves,silent,zero]
  rw [D.reducedSize] at size
  omega


/-- It is enough to omit one extra vertex u on the left, together
with a and x and all unexposed vertices of the right side. -/
theorem trial (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 2*m-3)
    (zc : z ∈ nbr G A b) (full : Thin.Full G (B.erase b) x z)
    (u : Fin n) (ur : u ∈ rest G A b) (ua : u ≠ a) (ux : u ≠ x) :
    off G ({u,x,a} ∪ rest G B a) u ≤ 1 := by
  let L : Nodes n := {u,x,a}
  have width := D.C.pack.width
  have xa : x ≠ a := by
    intro e
    subst x
    have small := (D.C.shape a D.fa).2.2.2
    omega
  have size : L.card = 3 := by simp [L,ux,ua,xa]
  have li : L ⊆ rest G A b := by
    intro y hy
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ur
    · exact xr
    · exact D.inRest
  have sub : L ∪ rest G B a ⊆ rest G A b ∪ rest G B a :=
    Finset.union_subset_union li (Finset.Subset.refl _)
  have dis := D.dis.mono li (Finset.Subset.refl _)
  by_contra many
  change ¬ off G (L ∪ rest G B a) u ≤ 1 at many
  have enough := D.C.small (L ∪ rest G B a) (fun _ h => D.inside (sub h)) (by
    intro y hy
    rcases Finset.mem_union.mp hy with l | r
    · simp only [L,Finset.mem_insert,Finset.mem_singleton] at l
      rcases l with e | e | e
      · subst y; omega
      · subst y
        exact (D.guarded (x:=x) (fun _ h => full.seen _ (D.centersOff.sub h))).trans (shrink G sub _)
      · subst y; exact D.safeA.trans (shrink G sub _)
    · exact (D.safeOther xr rank zc full y r).trans (shrink G sub _))
  rw [Finset.card_union_of_disjoint dis,size,D.swap.remaining] at enough
  omega

theorem restricted (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 2*m-3)
    (zc : z ∈ nbr G A b) (full : Thin.Full G (B.erase b) x z)
    (u : Fin n) (ur : u ∈ rest G A b) (ux : u ≠ x) :
    G.trianglesAt u ≤ m-2 := by
  by_cases ua : u = a
  · subst u
    have width := D.C.pack.width
    have low := (D.C.shape a D.fa).2.2.2
    omega
  have noX : G.adj u x ≠ true := by
    intro edge
    have un : u ∉ B.erase b := fun h =>
      D.C.outside (restIn G A b ur) (Finset.mem_erase.mp h).2
    have uz := D.reduced xr u z ((G.symm _ _).trans edge) full.edge un full.out
    subst z
    exact (Finset.mem_sdiff.mp ur).2 zc
  have t : Thin G ({u,x,a} ∪ rest G B a) u :=
    (thinOff _ _ _).mpr (D.trial xr rank zc full u ur ua ux)
  have quiet : Thin G (insert a (leaves G B a b)) u := by
    apply t.restrict
    intro y hy edge
    rcases Finset.mem_union.mp hy with l | r
    · simp only [Finset.mem_insert,Finset.mem_singleton] at l
      rcases l with eq | eq | eq
      · subst y; exact False.elim (edgeNe G edge rfl)
      · subst y; exact False.elim (noX edge)
      · exact Finset.mem_insert.mpr (Or.inl eq)
    · have yb : y ≠ b := by
        intro eq
        subst y
        exact restOff G ur ((G.symm _ _).trans edge)
      obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp r
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨yb,mem⟩,out⟩))
  have cap := quiet.bound
  obtain ⟨silent,size⟩ := D.independent (D.tight xr rank).2
  rw [silent,size] at cap
  omega

theorem cannotFit (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 2*m-3) : False := by
  obtain ⟨z,zc,full⟩ := D.extra xr rank
  have width := D.C.pack.width
  have out : b ∉ (rest G A b).erase x := fun h =>
    D.C.swap.outside D.swap.aa (restIn G A b (Finset.mem_erase.mp h).2)
  have sub : insert b ((rest G A b).erase x) ⊆ A ∪ B := by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst y; exact D.C.rightIn D.swap.aa
    · exact D.C.leftIn (restIn G A b (Finset.mem_erase.mp h).2)
  have cap := D.C.cap _ (m-3) sub (by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst y
      have low := (D.C.swap.shape b D.swap.fa).2.2.2
      omega
    · obtain ⟨ne,yr⟩ := Finset.mem_erase.mp h
      have le := D.restricted xr rank zc full y yr ne
      omega)
  rw [Finset.card_insert_of_notMem out,Finset.card_erase_of_mem xr,D.remaining] at cap
  omega

theorem impossible : False := by
  rcases D.findTop with ⟨x,hx,r⟩ | ⟨x,hx,r⟩
  · exact D.cannotFit hx r
  · exact D.swap.cannotFit hx r

end Duo
#print axioms Duo.trial
#print axioms Duo.restricted
#print axioms Duo.impossible
end Formal384b.H11Strict.Even
