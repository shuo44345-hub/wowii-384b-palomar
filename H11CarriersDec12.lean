module

public import H11CarrierEdgesDec12

@[expose] public section

namespace Formal384b.H11Carry
open H11SinglePendant H11Rank H11Reserve
variable {n : Nat} {G : Graph n}

/-- A genuine ordinary ear, with both ends high. -/
def EarAt (G : Graph n) (a x y : Fin n) : Prop :=
  G.degree a = 2 ∧ 3 ≤ G.degree x ∧ 3 ≤ G.degree y ∧
  G.adj a x = true ∧ G.adj a y = true ∧ G.adj x y = true

def Tip (G : Graph n) (a : Fin n) : Prop := ∃ x y, EarAt G a x y

theorem EarAt.ends {a x y : Fin n} (ear : EarAt G a x y)
    (v : Fin n) (av : G.adj a v = true) : v = x ∨ v = y := by
  obtain ⟨d,_,_,ax,ay,xy⟩ := ear
  by_contra no
  have high := degreeAtLeastThree G a v x y (fun e => no (Or.inl e))
    (fun e => no (Or.inr e)) (edgeNe G xy) av ax ay
  omega

theorem Tip.dual {a : Fin n} (tip : Tip G a) : Dual G a := by
  obtain ⟨x,y,p⟩ := tip
  refine ⟨p.1,?_⟩
  intro v av
  rcases p.ends v av with rfl | rfl
  · exact p.2.1
  exact p.2.2.1

structure Pack (G : Graph n) where
  C : Finset (Fin n)
  two : ∀ t ∈ C, G.degree t = 2
  ind : ∀ t ∈ C, ∀ v ∈ C, G.adj t v ≠ true
  allTips : ∀ t, Tip G t → t ∈ C
  cover : Carries G C
  atMost : ∀ a ∈ C, ∀ b ∈ C, ¬ Tip G a → ¬ Tip G b → a = b

theorem pack (G : Graph n) (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) :
    Nonempty (Pack G) := by
  classical
  let sel : Finset (Fin n) := if h : ∃ t, Short G t then {h.choose} else ∅
  have one (a : Fin n) (ha : a ∈ sel) : Short G a := by
    unfold sel at ha
    split at ha
    · rename_i h
      rw [Finset.mem_singleton.mp ha]
      exact h.choose_spec
    exact False.elim (Finset.notMem_empty _ ha)
  have same (a b : Fin n) (ha : a ∈ sel) (hb : b ∈ sel) : a = b := by
    unfold sel at ha hb
    split at ha
    · rename_i h
      rw [dif_pos h] at hb
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    exact False.elim (Finset.notMem_empty _ ha)
  have hit (a b : Fin n) (sa : Short G a) (db : G.degree b ≤ 2)
      (ab : G.adj a b = true) : a ∈ sel ∨ b ∈ sel := by
    have h : ∃ t, Short G t := ⟨a,sa⟩
    have hs : h.choose ∈ sel := by simp [sel,h]
    have sh := h.choose_spec
    by_cases eq : h.choose = a
    · exact Or.inl (eq ▸ hs)
    have e := shortAdjacent G bad a _ sa sh (Ne.symm eq)
    have hb := uniqueLow G bad a _ b sa.1 sh.1.le db e ab
    exact Or.inr (hb ▸ hs)
  let C := Finset.univ.filter (fun t => Tip G t ∨ t ∈ sel)
  have mem (t : Fin n) : t ∈ C ↔ Tip G t ∨ t ∈ sel := by simp [C]
  have two (t : Fin n) (tc : t ∈ C) : G.degree t = 2 :=
    ((mem t).mp tc).elim (fun tip => tip.dual.1) (fun ts => (one t ts).1)
  have inc (t : Fin n) (p : Tip G t) : t ∈ C := (mem t).mpr (Or.inl p)
  refine ⟨⟨C,two,?_,inc,?_,?_⟩⟩
  · intro t tc v vc tv
    rcases (mem t).mp tc with tip | ts
    · have high := tip.dual.2 v tv
      have d := two v vc
      omega
    rcases (mem v).mp vc with tip | vs
    · have high := tip.dual.2 t ((G.symm _ _).trans tv)
      have d := two t tc
      omega
    exact edgeNe G tv (same t v ts vs)
  · intro x xh a b xa xb ab
    have hx := (memHigh G x).mp xh
    have da := triangleDegree G x a b xa xb ab
    have db := triangleDegree G x b a xb xa ((G.symm _ _).trans ab)
    by_cases ha : 3 ≤ G.degree a
    · by_cases hb : 3 ≤ G.degree b
      · exact Or.inl ⟨(memHigh G a).mpr ha,(memHigh G b).mpr hb⟩
      exact Or.inr (Or.inr (inc b ⟨x,a,by omega,hx,ha,(G.symm _ _).trans xb,
        (G.symm _ _).trans ab,xa⟩))
    by_cases hb : 3 ≤ G.degree b
    · exact Or.inr (Or.inl (inc a ⟨x,b,by omega,hx,hb,(G.symm _ _).trans xa,ab,xb⟩))
    have alt := hit a b ⟨by omega,b,ab,by omega⟩ (by omega) ab
    exact Or.inr (alt.imp (fun h => (mem a).mpr (Or.inr h)) (fun h => (mem b).mpr (Or.inr h)))
  · intro a ac b bc na nb
    exact same a b (((mem a).mp ac).resolve_left na) (((mem b).mp bc).resolve_left nb)

#print axioms pack
end Formal384b.H11Carry
