module

public import HAnchorCutDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11Strict
variable {n : Nat} {G : Graph n} {P Q L M : Nodes n} {t v x : Fin n}

def contacts (G : Graph n) (t : Fin n) := nbr G Finset.univ t

theorem member (G : Graph n) (t x : Fin n) : x ∈ contacts G t ↔ G.adj t x = true := by
  simp [contacts,nbr]

theorem pairSize (G : Graph n) (t : Fin n) (dt : G.degree t = 2) : (contacts G t).card = 2 :=
  (degreeAll G t).trans dt

theorem padOne (G : Graph n) (t : Fin n) (dt : G.degree t = 2) :
    Pads G (contacts G t) {t} := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    rw [Finset.mem_singleton.mp hy,dt]
  · intro y hy z yz
    have e := Finset.mem_singleton.mp hy
    subst y
    exact (member G _ _).mpr yz
  · intro x hx
    exact ⟨t,Finset.mem_singleton_self _,(member G _ _).mp hx⟩

theorem padEmpty (G : Graph n) : Pads G ∅ ∅ := by
  constructor <;> simp

theorem Pads.join (D : Pads G P L) (E : Pads G Q M) : Pads G (P ∪ Q) (L ∪ M) := by
  refine ⟨?_,?_,?_⟩
  · intro y h
    exact (Finset.mem_union.mp h).elim (D.two _) (E.two _)
  · intro y h z e
    exact Finset.mem_union.mpr ((Finset.mem_union.mp h).imp
      (fun m => D.pin _ m _ e) (fun m => E.pin _ m _ e))
  · intro x h
    rcases Finset.mem_union.mp h with l | r
    · obtain ⟨y,yl,yx⟩ := D.paid x l
      exact ⟨y,Finset.mem_union.mpr (Or.inl yl),yx⟩
    · obtain ⟨y,yr,yx⟩ := E.paid x r
      exact ⟨y,Finset.mem_union.mpr (Or.inr yr),yx⟩

theorem rootsHigh (C : Core G) (dt : G.degree t = 2) : contacts G t ⊆ actualHigh G := by
  obtain ⟨p,q,_,hp,hq,tp,tq,pq⟩ := C.tip t dt
  have eq : contacts G t = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset ((member G t p).mpr tp)
        (Finset.singleton_subset_iff.mpr ((member G t q).mpr tq))
    · rw [pairSize G t dt]
      simp [edgeNe G pq]
  rw [eq]
  exact Finset.insert_subset ((memHigh G p).mpr hp)
    (Finset.singleton_subset_iff.mpr ((memHigh G q).mpr hq))

theorem pairApart (C : Core G) (dt : G.degree t = 2) (dv : G.degree v = 2) (ne : t ≠ v) :
    Disjoint (contacts G t) (contacts G v) :=
  Finset.disjoint_left.mpr (fun x hx hy =>
    ne (C.matching t v x dt dv ((member G t x).mp hx) ((member G v x).mp hy)))

theorem uniqueLow (C : Core G) (dt : G.degree t = 2) (hx : x ∈ contacts G t)
    (y : Fin n) (xy : G.adj x y = true) (out : y ∉ actualHigh G) : y = t := by
  obtain ⟨z,xz,yz⟩ := C.paid x y xy
  have low := H11Reserve.triangleDegree G x y z xy xz yz
  rw [memHigh] at out
  exact C.matching y t x (by omega) dt ((G.symm _ _).trans xy) ((member G t x).mp hx)

theorem highFloor (C : Core G) (dt : G.degree t = 2) (hx : x ∈ contacts G t) :
    2 ≤ degreeOn G (actualHigh G) x := by
  have d := (memHigh G x).mp (rootsHigh C dt hx)
  have le := singleDegree G Finset.univ (actualHigh G) x ⟨t,by
    intro y _ xy
    by_cases yh : y ∈ actualHigh G
    · exact Or.inr yh
    · exact Or.inl (uniqueLow C dt hx y xy yh)⟩
  rw [degreeAll] at le
  omega

theorem rankTwo (C : Core G) (dt : G.degree t = 2) (hx : x ∈ contacts G t)
    (small : degreeOn G (actualHigh G) x ≤ 2) : G.trianglesAt x = 2 := by
  have tx := (member G t x).mp hx
  have out : t ∉ actualHigh G := by rw [memHigh]; omega
  have thin : Thin G (actualHigh G) x := by
    intro y z xy xz yo zo
    exact (uniqueLow C dt hx y xy yo).trans (uniqueLow C dt hx z xz zo).symm
  let N := nbr G (actualHigh G) x
  have sz : N.card ≤ 2 := small
  have prod := H11SinglePendant.Cycle.edgeBound G N
  have cap := Nat.mul_le_mul sz (show N.card-1 ≤ 1 by omega)
  have ne : x ∉ nbr G N t := by simp [N,nbr,G.loopless]
  have le := degreeLower G t (insert x (nbr G N t)) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with h | h
    · subst y; exact tx
    · exact (Finset.mem_filter.mp h).2)
  rw [Finset.card_insert_of_notMem ne,dt] at le
  have floor := C.floor x (rootsHigh C dt hx)
  have eq : G.trianglesAt x = edgeCount G N + (nbr G N t).card :=
    thin.split out ((G.symm _ _).trans tx)
  omega

#print axioms rootsHigh
#print axioms highFloor
#print axioms rankTwo
end Formal384b.Anchored
