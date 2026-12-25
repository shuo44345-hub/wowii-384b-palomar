module

public import H11StrictFocusDec12
public import H11StrictSameDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n} {A B : Nodes n} {a b x z : Fin n}

def leaves (G : Graph n) (B : Nodes n) (a b : Fin n) :=
  B.erase b \ nbr G B a

namespace Duo
variable (D : Duo G A B a b)
include D

theorem noLeaves : a ∉ leaves G B a b := fun h =>
  D.C.outside D.aa (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2

theorem independent (lim : edgeCount G (B.erase b) + 1 = (B.erase b).card) :
    edgeCount G (insert a (leaves G B a b)) = 0 ∧
      (insert a (leaves G B a b)).card = 3 := by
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
  rw [D.four] at size
  omega

theorem safeLast (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 7)
    (zc : z ∈ nbr G A b) (full : Thin.Full G (B.erase b) x z)
    (u : Fin n) (ur : u ∈ rest G A b) (ua : u ≠ a) (ux : u ≠ x) :
    2 ≤ off G (rest G A b ∪ rest G B a) u := by
  have xa : x ≠ a := by
    intro e
    subst x
    have small := (D.C.shape a D.fa).2.2.2
    omega
  have leftEq : rest G A b = {u,x,a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ur
      · exact xr
      · exact D.inRest
    · rw [D.three]
      simp [ux,ua,xa]
  have noX : G.adj u x ≠ true := by
    intro edge
    have un : u ∉ B.erase b := fun h =>
      D.C.outside (restIn G A b ur) (Finset.mem_erase.mp h).2
    have uz := D.reduced xr u z ((G.symm _ _).trans edge) full.edge un full.out
    subst z
    exact (Finset.mem_sdiff.mp ur).2 zc
  by_contra low
  have t : Thin G (rest G A b ∪ rest G B a) u := (thinOff _ _ _).mpr (by omega)
  have quiet : Thin G (insert a (leaves G B a b)) u := by
    apply t.restrict
    intro y hy edge
    rcases Finset.mem_union.mp hy with l | r
    · rw [leftEq] at l
      simp only [Finset.mem_insert,Finset.mem_singleton] at l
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
  obtain ⟨silent,three⟩ := D.independent (D.tight xr rank).2
  rw [silent,three] at cap
  have lb := D.C.fourth (by rw [D.left,D.right]; simp) u (restIn G A b ur)
    (by rw [D.left]; exact fun h => ua (Finset.mem_singleton.mp h))
  omega

theorem omitSix (xr : x ∈ rest G A b) (rank : G.trianglesAt x = 7) : False := by
  obtain ⟨z,zc,full⟩ := D.extra xr rank
  have bad := D.C.small _ D.inside (by
    intro u hu
    rcases Finset.mem_union.mp hu with l | r
    · by_cases ua : u = a
      · subst u; exact D.safeA
      by_cases ux : u = x
      · subst u; exact D.guarded (fun _ h => full.seen _ (D.centersOff.sub h))
      exact D.safeLast xr rank zc full u l ua ux
    · exact D.safeOther xr rank zc full u r)
  rw [D.six] at bad
  omega

theorem impossible : False := by
  rcases D.findSeven with ⟨x,hx,r⟩ | ⟨x,hx,r⟩
  · exact D.omitSix hx r
  · exact D.swap.omitSix hx r

end Duo

theorem Counter.impossible (C : Counter G A B) : False := by
  have le := C.few
  by_cases left : (fragile G A).card = 0
  · by_cases right : (fragile G B).card = 0
    · exact C.noZero left right
    by_cases one : (fragile G B).card = 1
    · exact C.swap.noOne one left
    exact C.swap.noSame (by omega) left
  by_cases right : (fragile G B).card = 0
  · by_cases one : (fragile G A).card = 1
    · exact C.noOne one right
    exact C.noSame (by omega) right
  obtain ⟨a,fa⟩ := Finset.card_eq_one.mp (show (fragile G A).card = 1 by omega)
  obtain ⟨b,fb⟩ := Finset.card_eq_one.mp (show (fragile G B).card = 1 by omega)
  exact (show Duo G A B a b from ⟨C,fa,fb⟩).impossible

#print axioms Duo.safeLast
#print axioms Duo.impossible
#print axioms Counter.impossible
end Formal384b.H11Strict
