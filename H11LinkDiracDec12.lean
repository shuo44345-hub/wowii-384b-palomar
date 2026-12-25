module

public import H11CycleCompleteDec12
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Six-vertex Dirac by improving one missing cyclic edge.
All vertices and all edge indicators refer to G. -/
namespace Formal384b.H11SinglePendant.Link
open H11Rank Cycle
variable {n : Nat}
abbrev Nodes (n : Nat) := Finset (Fin n)

def score (G : Graph n) (a b c d e f : Fin n) : Nat :=
  bit G a b + bit G b c + bit G c d + bit G d e + bit G e f + bit G f a

def Hex (G : Graph n) (W : Nodes n) : Prop :=
  ∃ a b c d e f : Fin n, ({a,b,c,d,e,f} : Nodes n) ⊆ W ∧
    ({a,b,c,d,e,f} : Nodes n).card = 6 ∧ score G a b c d e f = 6

def Best (G : Graph n) (W : Nodes n) (a b c d e f : Fin n) : Prop :=
  W = {a,b,c,d,e,f} ∧ ∀ p q r s t u : Fin n, W = {p,q,r,s,t,u} →
    score G p q r s t u ≤ score G a b c d e f

theorem scoreCap (G : Graph n) (a b c d e f : Fin n) : score G a b c d e f ≤ 6 := by
  have h1 := bitLe G a b
  have h2 := bitLe G b c
  have h3 := bitLe G c d
  have h4 := bitLe G d e
  have h5 := bitLe G e f
  have h6 := bitLe G f a
  unfold score
  omega

theorem bestExists (G : Graph n) (W : Nodes n) (six : W.card = 6) :
    ∃ a b c d e f : Fin n, Best G W a b c d e f := by
  classical
  let S := (Finset.range 7).filter fun k => ∃ a b c d e f : Fin n,
    W = {a,b,c,d,e,f} ∧ score G a b c d e f = k
  have mem (a b c d e f : Fin n) (h : W = {a,b,c,d,e,f}) : score G a b c d e f ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (scoreCap G a b c d e f)),
      a,b,c,d,e,f,h,rfl⟩
  have ne : S.Nonempty := by
    obtain ⟨a,T,_,h1,t⟩ := Finset.card_eq_succ.mp six
    obtain ⟨b,U,_,h2,u⟩ := Finset.card_eq_succ.mp t
    obtain ⟨c,d,e,f,_,_,_,_,_,_,h3⟩ := Finset.card_eq_four.mp u
    exact ⟨_,mem a b c d e f (by rw [← h1,← h2,h3])⟩
  obtain ⟨a,b,c,d,e,f,h,eq⟩ := (Finset.mem_filter.mp (S.max'_mem ne)).2
  refine ⟨a,b,c,d,e,f,h,?_⟩
  intro p q r s t u hyp
  rw [eq]
  exact Finset.le_max' S _ (mem _ _ _ _ _ _ hyp)

theorem degreeInsLe (G : Graph n) (W : Nodes n) (x y : Fin n) :
    degreeOn G (insert y W) x ≤ bit G x y + degreeOn G W x := by
  by_cases h : y ∈ W
  · rw [Finset.insert_eq_of_mem h]
    omega
  · exact (degreeAdd G W y x h).le

theorem rowBound (G : Graph n) (a b c d e f x : Fin n) :
    degreeOn G {a,b,c,d,e,f} x ≤
      bit G x a + bit G x b + bit G x c + bit G x d + bit G x e + bit G x f := by
  have l1 := degreeInsLe G {b,c,d,e,f} x a
  have l2 := degreeInsLe G {c,d,e,f} x b
  have l3 := degreeInsLe G {d,e,f} x c
  have l4 := degreeInsLe G {e,f} x d
  have l5 := degreeInsLe G {f} x e
  have l6 : degreeOn G {f} x = bit G x f := by
    unfold degreeOn
    rw [Finset.card_filter]
    simp [bit]
  omega

variable {G : Graph n} {W : Nodes n} {a b c d e f : Fin n}

theorem Best.rotate (h : Best G W a b c d e f) : Best G W b c d e f a := by
  constructor
  · rw [h.1]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm]
  intro p q r s t u he
  have l := h.2 p q r s t u he
  unfold score at l ⊢
  omega

theorem Best.last (h : Best G W a b c d e f) (minimum : ∀ x ∈ W, 3 ≤ degreeOn G W x) :
    bit G f a = 1 := by
  have da := minimum a (by rw [h.1]; simp)
  have df := minimum f (by rw [h.1]; simp)
  rw [h.1] at da df
  have left := da.trans (rowBound G a b c d e f a)
  have right := df.trans (rowBound G a b c d e f f)
  rw [bitOff _ _ _ (show G.adj a a ≠ true by simp [G.loopless]),bitRev G a f] at left
  rw [bitOff _ _ _ (show G.adj f f ≠ true by simp [G.loopless])] at right
  have h1 := h.2 a b f e d c (by
    rw [h.1]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  have h2 := h.2 a b c f e d (by
    rw [h.1]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  have h3 := h.2 a b c d f e (by
    rw [h.1]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  unfold score at h1 h2 h3
  rw [bitRev G b f,bitRev G f e,bitRev G e d,bitRev G d c,bitRev G c a] at h1
  rw [bitRev G c f,bitRev G f e,bitRev G e d,bitRev G d a] at h2
  rw [bitRev G d f,bitRev G f e,bitRev G e a] at h3
  have b1 := bitLe G a b
  have b2 := bitLe G b c
  have b3 := bitLe G c d
  have b4 := bitLe G d e
  have b5 := bitLe G f e
  have b6 := bitLe G f a
  omega

theorem sixDirac (G : Graph n) (W : Nodes n) (six : W.card = 6)
    (minimum : ∀ x ∈ W, 3 ≤ degreeOn G W x) : Hex G W := by
  obtain ⟨a,b,c,d,e,f,h⟩ := bestExists G W six
  refine ⟨a,b,c,d,e,f,by rw [h.1],by rw [← h.1,six],?_⟩
  unfold score
  rw [h.last minimum,h.rotate.last minimum,h.rotate.rotate.last minimum,
      h.rotate.rotate.rotate.last minimum,h.rotate.rotate.rotate.rotate.last minimum,
      h.rotate.rotate.rotate.rotate.rotate.last minimum]

theorem sixLow (G : Graph n) (W : Nodes n) (six : W.card = 6) (no : ¬ Hex G W) :
    ∃ a ∈ W, degreeOn G W a ≤ 2 := by
  by_contra fail
  apply no (sixDirac G W six ?_)
  intro x hx
  by_contra small
  exact fail ⟨x,hx,by omega⟩

#print axioms sixDirac
#print axioms sixLow
end Formal384b.H11SinglePendant.Link
