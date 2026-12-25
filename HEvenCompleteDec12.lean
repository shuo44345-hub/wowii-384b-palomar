module

public import HEvenObstructionDec12
public import HEvenSpareDec12
public import HEvenOppositeDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {a c u v : Fin n}

namespace Same
variable (S : Same m G A B a c u v)
include S

theorem middleRank {w q : Fin n} (wm : w ∈ middle A a c u v)
    (choice : Pick G w (nbr G B c) q) (safe : SafeQ G B c w q) :
    G.trianglesAt w ≤ (m-4)+2+(m-4)/2 := by
  obtain ⟨p,pick⟩ := pickAny G w (nbr G B a) S.centerSizeA
  rcases S.alternatives wm pick choice safe with t | l | r
  · have cap := t.bound
    have le := S.spareEdges
    rw [S.spareSize] at cap
    omega
  · rw [trueRank]
    have le := (edgeMono G l).trans (S.onePair _ (Finset.filter_subset _ _) S.centerSizeA)
    omega
  · rw [trueRank]
    have le := (edgeMono G r).trans (S.onePair _ (Finset.filter_subset _ _) S.centerSizeC)
    omega

theorem impossible : False := by
  obtain ⟨W,sub,size,picks⟩ := S.choices
  let Y := spare G B a c
  let L : Nodes n := {a,c}
  have wa : W ⊆ A := fun _ h => (middleInfo (sub h)).1
  have la : L ⊆ A := Finset.insert_subset S.aa (Finset.singleton_subset_iff.mpr S.ca)
  have left : L ∪ W ⊆ A := Finset.union_subset la wa
  have yb : Y ⊆ B := Finset.sdiff_subset
  have dis : Disjoint L W := by
    apply Finset.disjoint_left.mpr
    intro x xl xw
    obtain ⟨_,na,nc,_,_⟩ := middleInfo (sub xw)
    exact (Finset.mem_insert.mp xl).elim na (fun h => nc (Finset.mem_singleton.mp h))
  have wide := S.C.pack.width
  have cap := S.C.cap _ ((m-4)+1+(m-4)/2) (Finset.union_subset_union left yb) (by
    intro x hx
    rcases Finset.mem_union.mp hx with h | y
    · rcases Finset.mem_union.mp h with l | w
      · have f : x ∈ fragile G A := by rw [S.left]; exact l
        have bound := (S.C.shape x f).2.2.2
        omega
      · obtain ⟨q,choice,safe⟩ := picks x w
        have bound := S.middleRank (sub w) choice safe
        omega
    · have bound := S.spareRank y
      omega)
  have two : L.card = 2 := by simp [L,S.ac]
  have count : Y.card = m-4 := S.spareSize
  rw [Finset.card_union_of_disjoint (S.C.apart.mono left yb),
    Finset.card_union_of_disjoint dis,two,count] at cap
  omega

end Same

theorem Counter.noSame (C : Counter m G A B) (two : (fragile G A).card = 2)
    (none : (fragile G B).card = 0) : False := by
  obtain ⟨a,c,u,v,S⟩ := makeSame C two none
  exact S.impossible

theorem Counter.impossible (C : Counter m G A B) : False := by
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
  exact (show Duo m G A B a b from ⟨C,fa,fb⟩).impossible

#print axioms Same.impossible
#print axioms Counter.impossible
end Formal384b.H11Strict.Even
