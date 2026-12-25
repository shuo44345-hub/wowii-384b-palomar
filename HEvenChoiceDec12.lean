module

public import HEvenSameTrialDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {a c u v w p q r : Fin n}

/-- If a pair contains any neighbor, choose one. -/
def Pick (G : Graph n) (w : Fin n) (P : Nodes n) (p : Fin n) : Prop :=
  p ∈ P ∧ ∀ y ∈ P, G.adj w y = true → G.adj w p = true

theorem pickAny (G : Graph n) (w : Fin n) (P : Nodes n) (two : P.card = 2) :
    ∃ p, Pick G w P p := by
  by_cases hit : ∃ y ∈ P, G.adj w y = true
  · obtain ⟨p,h,e⟩ := hit
    exact ⟨p,h,fun _ _ _ => e⟩
  · obtain ⟨p,h⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    exact ⟨p,h,fun y hy e => False.elim (hit ⟨y,hy,e⟩)⟩

/-- The other vertex of the second pair is safe when keeping r,
either by four guards or a retained neighbor or no edge to w. -/
def SafeQ (G : Graph n) (B : Nodes n) (c w r : Fin n) : Prop :=
  ∀ q ∈ nbr G B c, q ≠ r → 4 ≤ off G B q ∨ G.adj q r = true ∨ G.adj q w ≠ true

theorem switchQ (G : Graph n) (B : Nodes n) (c w q r : Fin n)
    (pair : nbr G B c = {q,r}) (safe : 4 ≤ off G B q ∨ G.adj q r = true ∨ G.adj q w ≠ true) :
    ∃ y, Pick G w (nbr G B c) y ∧ SafeQ G B c w y := by
  have cq : q ∈ nbr G B c := by rw [pair]; simp
  have cr : r ∈ nbr G B c := by rw [pair]; simp
  have primary : SafeQ G B c w r := by
    intro t ht ne
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at ht
    have eq := ht.resolve_right ne
    subst t
    exact safe
  by_cases yes : G.adj w r = true
  · exact ⟨r,⟨cr,fun _ _ _ => yes⟩,primary⟩
  refine ⟨q,⟨cq,?_⟩,?_⟩
  · intro t ht edge
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with e | e
    · subst t; exact edge
    · subst t; exact False.elim (yes edge)
  · intro t ht ne
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at ht
    have eq := ht.resolve_left ne
    subst t
    exact Or.inr (Or.inr (fun e => yes ((G.symm _ _).trans e)))

namespace Same
variable (S : Same m G A B a c u v)
include S

theorem oneThreat (hq : q ∈ nbr G B c) (hr : r ∈ nbr G B c) (ne : q ≠ r)
    (low : ¬ 4 ≤ off G B q) (missing : G.adj q r ≠ true) :
    (nbr G (middle A a c u v) q).card ≤ 1 := by
  let H := nbr G (middle A a c u v) q
  have qv := S.bottomMate hq hr ne missing
  have qc := (G.symm _ _).trans (Finset.mem_filter.mp hq).2
  have inH (y : Fin n) (hy : y ∈ H) : y ∈ middle A a c u v := (Finset.mem_filter.mp hy).1
  have cv : c ≠ v := S.cvNe
  have vo : v ∉ H := fun hv => (middleInfo (inH v hv)).2.2.2.2 rfl
  have co : c ∉ insert v H := by
    intro h
    rcases Finset.mem_insert.mp h with e | e
    · exact cv e
    · exact (middleInfo (inH c e)).2.2.1 rfl
  have sub : insert c (insert v H) ⊆ nbr G A q := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e | h
    · subst t; exact Finset.mem_filter.mpr ⟨S.ca,qc⟩
    rcases Finset.mem_insert.mp h with e | e
    · subst t; exact Finset.mem_filter.mpr ⟨S.va,qv⟩
    · exact Finset.mem_filter.mpr ⟨(middleInfo (inH _ e)).1,(Finset.mem_filter.mp e).2⟩
  have le := (Finset.card_le_card sub).trans (S.C.swap.cross q)
  rw [Finset.card_insert_of_notMem co,Finset.card_insert_of_notMem vo] at le
  change H.card ≤ 1
  omega

theorem choices :
    ∃ W ⊆ middle A a c u v, m-4 ≤ W.card + 1 ∧
      ∀ w ∈ W, ∃ y, Pick G w (nbr G B c) y ∧ SafeQ G B c w y := by
  obtain ⟨q,r,ne,pair⟩ := Finset.card_eq_two.mp S.centerSizeC
  have size := S.middleSize
  by_cases easy : 4 ≤ off G B q ∨ G.adj q r = true
  · refine ⟨_,Finset.Subset.refl _,by omega,?_⟩
    intro w _
    exact switchQ G B c w q r pair (easy.imp_right Or.inl)
  have small : ¬ 4 ≤ off G B q := fun e => easy (Or.inl e)
  have missing : G.adj q r ≠ true := fun e => easy (Or.inr e)
  have h := S.oneThreat (q:=q) (r:=r) (by rw [pair]; simp) (by rw [pair]; simp) ne small missing
  let W := middle A a c u v
  let J := nbr G W q
  refine ⟨W \ J,Finset.sdiff_subset,?_,?_⟩
  · have le : W.card ≤ (W \ J).card + J.card := Finset.card_le_card_sdiff_add_card
    change J.card ≤ 1 at h
    change W.card = m-4 at size
    omega
  · intro w hw
    obtain ⟨ww,notHit⟩ := Finset.mem_sdiff.mp hw
    apply switchQ G B c w q r pair
    exact Or.inr (Or.inr (fun e => notHit (Finset.mem_filter.mpr ⟨ww,e⟩)))

end Same
#print axioms switchQ
#print axioms Same.choices
end Formal384b.H11Strict.Even
