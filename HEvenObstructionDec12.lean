module

public import HEvenChoiceDec12

@[expose] public section

namespace Formal384b.H11Strict.Even.Same
open H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {a c u v w p q : Fin n}
variable (S : Same m G A B a c u v)
include S

theorem distinctChoices (hp : p ∈ nbr G B a) (hq : q ∈ nbr G B c) : p ≠ q := by
  intro e
  subst q
  exact Finset.disjoint_left.mp S.separate hp hq

theorem protectedB (wm : w ∈ middle A a c u v) (hp : p ∈ nbr G B a)
    (hq : q ∈ nbr G B c) (safe : SafeQ G B c w q) (y : Fin n) (yb : y ∈ B)
    (out : y ∉ ({p,q} : Nodes n)) :
    degreeOn G {a,c,w} y + 2 ≤ off G B y + degreeOn G {p,q} y := by
  obtain ⟨_,wa,wc,_,_⟩ := middleInfo wm
  have pq := S.distinctChoices hp hq
  have yp : y ≠ p := fun h => out (Finset.mem_insert.mpr (Or.inl h))
  have yq : y ≠ q := fun h => out (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  rw [degreeTriple G y S.ac wa.symm wc.symm,degreePair G y pq]
  have d := S.threeB y yb
  have le := bitLe G y w
  by_cases ya : G.adj y a = true
  · have hit : y ∈ nbr G B a := Finset.mem_filter.mpr ⟨yb,(G.symm _ _).trans ya⟩
    have yc : G.adj y c ≠ true := fun e =>
      Finset.disjoint_left.mp S.separate hit (Finset.mem_filter.mpr ⟨yb,(G.symm _ _).trans e⟩)
    rw [bitBy _ _ _ ya,bitOff _ _ _ yc,bitBy _ _ _ (S.topEdge hit hp yp)]
    omega
  rw [bitOff _ _ _ ya]
  by_cases yc : G.adj y c = true
  · rw [bitBy _ _ _ yc]
    have hit : y ∈ nbr G B c := Finset.mem_filter.mpr ⟨yb,(G.symm _ _).trans yc⟩
    rcases safe y hit yq with many | keep | miss
    · omega
    · rw [bitBy _ _ _ keep]; omega
    · rw [bitOff _ _ _ miss]; omega
  · rw [bitOff _ _ _ yc]; omega

theorem blocked (wm : w ∈ middle A a c u v) (hp : p ∈ nbr G B a)
    (hq : q ∈ nbr G B c) (safe : SafeQ G B c w q) :
    Thin G ({a,c,w} ∪ (B \ {p,q})) w := by
  obtain ⟨wa,na,nc,nu,nv⟩ := middleInfo wm
  obtain ⟨pb,ap⟩ := Finset.mem_filter.mp hp
  obtain ⟨qb,cq⟩ := Finset.mem_filter.mp hq
  have pq := S.distinctChoices hp hq
  have xa : ({a,c,w} : Nodes n) ⊆ A :=
    Finset.insert_subset S.aa (Finset.insert_subset S.ca (Finset.singleton_subset_iff.mpr wa))
  have kb : ({p,q} : Nodes n) ⊆ B := Finset.insert_subset pb (Finset.singleton_subset_iff.mpr qb)
  apply (thinOff _ _ _).mpr
  by_contra many
  refine S.noTrial xa kb (by simp [S.ac,na.symm,nc.symm,pq]) ?_ (S.protectedB wm hp hq safe)
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with e | e | e
  · subst x
    exact S.mateGuard xa S.ua (by simp [S.auNe.symm,S.cuNe.symm,nu.symm])
      S.au (Finset.mem_insert_self p {q}) pb ap
  · subst x
    exact S.mateGuard xa S.va (by simp [S.avNe.symm,S.cvNe.symm,nv.symm])
      S.cv (by simp) qb cq
  · subst x; omega

theorem offRoots (wm : w ∈ middle A a c u v) :
    G.adj w a ≠ true ∧ G.adj w c ≠ true := by
  obtain ⟨wa,_,_,nu,nv⟩ := middleInfo wm
  have out := S.C.outside wa
  constructor
  · intro e
    exact nu (S.C.allThin S.none a S.aa w u ((G.symm _ _).trans e) S.au out (S.C.outside S.ua))
  · intro e
    exact nv (S.C.allThin S.none c S.ca w v ((G.symm _ _).trans e) S.cv out (S.C.outside S.va))

theorem alternatives (wm : w ∈ middle A a c u v) (pp : Pick G w (nbr G B a) p)
    (qq : Pick G w (nbr G B c) q) (safe : SafeQ G B c w q) :
    Thin G (spare G B a c) w ∨
    nbr G Finset.univ w ⊆ spare G B a c ∪ nbr G B a ∨
    nbr G Finset.univ w ⊆ spare G B a c ∪ nbr G B c := by
  let T : Nodes n := {a,c,w} ∪ (B \ {p,q})
  have t : Thin G T w := S.blocked wm pp.1 qq.1 safe
  have wa := (middleInfo wm).1
  have kept (y : Fin n) (yb : y ∈ B) (yk : y ∈ ({p,q} : Nodes n)) : y ∉ T := by
    intro h
    rcases Finset.mem_union.mp h with l | r
    · have sub : ({a,c,w} : Nodes n) ⊆ A :=
        Finset.insert_subset S.aa (Finset.insert_subset S.ca (Finset.singleton_subset_iff.mpr wa))
      exact S.C.outside (sub l) yb
    · exact (Finset.mem_sdiff.mp r).2 yk
  have pb := (Finset.mem_filter.mp pp.1).1
  have qb := (Finset.mem_filter.mp qq.1).1
  have po := kept p pb (by simp)
  have qo := kept q qb (by simp)
  by_cases extra : ∃ z, z ∉ B ∧ G.adj w z = true
  · obtain ⟨z,out,edge⟩ := extra
    have zo : z ∉ T := by
      intro h
      rcases Finset.mem_union.mp h with l | r
      · simp only [Finset.mem_insert,Finset.mem_singleton] at l
        rcases l with e | e | e
        · subst z; exact (S.offRoots wm).1 edge
        · subst z; exact (S.offRoots wm).2 edge
        · subst z; exact edgeNe G edge rfl
      · exact out (Finset.mem_sdiff.mp r).1
    left
    apply (S.C.allThin S.none w wa).restrict
    intro y yb wy
    apply Finset.mem_sdiff.mpr
    refine ⟨yb,?_⟩
    intro h
    rcases Finset.mem_union.mp h with l | r
    · have eq := t z p edge (pp.2 y l wy) zo po
      exact out (eq.symm ▸ pb)
    · have eq := t z q edge (qq.2 y r wy) zo qo
      exact out (eq.symm ▸ qb)
  right
  have inB (y : Fin n) (wy : G.adj w y = true) : y ∈ B := by
    by_contra out
    exact extra ⟨y,out,wy⟩
  by_cases yes : G.adj w p = true
  · left
    intro y hy
    have wy := (Finset.mem_filter.mp hy).2
    by_cases hit : y ∈ nbr G B a
    · exact Finset.mem_union.mpr (Or.inr hit)
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_sdiff.mpr
    refine ⟨inB y wy,?_⟩
    intro h
    have hc := (Finset.mem_union.mp h).resolve_left hit
    exact S.distinctChoices pp.1 qq.1 (t p q yes (qq.2 y hc wy) po qo)
  · right
    intro y hy
    have wy := (Finset.mem_filter.mp hy).2
    by_cases hit : y ∈ nbr G B c
    · exact Finset.mem_union.mpr (Or.inr hit)
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_sdiff.mpr
    refine ⟨inB y wy,?_⟩
    intro h
    exact yes (pp.2 y ((Finset.mem_union.mp h).resolve_right hit) wy)

#print axioms blocked
#print axioms alternatives
end Formal384b.H11Strict.Even.Same
