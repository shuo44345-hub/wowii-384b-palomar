module

public import HAnchorSoloDec12

@[expose] public section

namespace Formal384b.Anchored.Solo
open EarMatching H11Rank H11SinglePendant H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
variable (S : Solo m G t p q A B)
include S

theorem aHigh : A ⊆ actualHigh G := S.cut.toRule.high
theorem bHigh : B ⊆ actualHigh G := S.cut.toRule.swap.high
theorem bOff {x : Fin n} (h : x ∈ B) : x ∉ ({p,q} : Nodes n) :=
  fun k => S.cut.toRule.out (S.cut.left k) h

theorem tOut : t ∉ actualHigh G := by rw [memHigh,S.two]; decide

theorem tipEdge (x : Fin n) : G.adj t x = true ↔ x ∈ ({p,q} : Nodes n) := by
  rw [← member,S.pair]

theorem highOnly {x : Fin n} (xh : x ∈ actualHigh G) (out : x ∉ ({p,q} : Nodes n))
    (y : Fin n) (xy : G.adj x y = true) : y ∈ actualHigh G := by
  apply (memHigh _ _).mpr
  by_contra low
  obtain ⟨z,xz,yz⟩ := S.C.paid x y xy
  have d := H11Reserve.triangleDegree G x y z xy xz yz
  have eq := S.only y (by omega)
  subst y
  exact out ((S.tipEdge x).mp ((G.symm _ _).trans xy))

theorem total {x : Fin n} (xh : x ∈ actualHigh G) (out : x ∉ ({p,q} : Nodes n)) :
    G.degree x = degreeOn G A x + degreeOn G B x := by
  have eq : nbr G Finset.univ x = nbr G (actualHigh G) x := by
    ext y
    simp only [nbr,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun e => ⟨S.highOnly xh out _ e,e⟩,And.right⟩
  rw [← degreeSum G A B S.cut.apart,S.cut.cover,← degreeAll]
  exact congrArg Finset.card eq

theorem offA {x : Fin n} (xa : x ∈ A) (out : x ∉ ({p,q} : Nodes n)) :
    off G A x = degreeOn G B x := by
  have sum := S.total (S.aHigh xa) out
  have eq := degreeOff G A x
  omega

theorem offB {x : Fin n} (xb : x ∈ B) : off G B x = degreeOn G A x := by
  have sum := S.total (S.bHigh xb) (S.bOff xb)
  have eq := degreeOff G B x
  omega

theorem aSafe {x : Fin n} (xa : x ∈ A) : 2 ≤ off G A x := S.cut.safe S.C S.pads x xa
theorem bSafe {x : Fin n} (xb : x ∈ B) : 2 ≤ off G B x := S.cut.swap.safe S.C (padEmpty G) x xb

theorem rankA (x : Fin n) (h : x ∈ flimsy G A B {p,q}) :
    degreeOn G A x = 1 ∧ degreeOn G B x = 2 ∧ G.degree x = 3 ∧ G.trianglesAt x ≤ 3 := by
  obtain ⟨f,d⟩ := Finset.mem_filter.mp h
  obtain ⟨xa,out⟩ := Finset.mem_sdiff.mp f
  have eq := S.total (S.aHigh xa) out
  have strict := S.strictA x xa out
  have hi := (memHigh G x).mp (S.aHigh xa)
  have val : G.degree x = 3 := by omega
  have prod := G.two_mul_trianglesAt_le_degree_product x
  rw [val] at prod
  omega

theorem rankB (x : Fin n) (h : x ∈ flimsy G B A (anchors G {p,q} B)) :
    degreeOn G B x = 1 ∧ degreeOn G A x = 2 ∧ G.degree x = 3 ∧ G.trianglesAt x ≤ 3 := by
  obtain ⟨f,d⟩ := Finset.mem_filter.mp h
  obtain ⟨xb,out⟩ := Finset.mem_sdiff.mp f
  have eq := S.total (S.bHigh xb) (S.bOff xb)
  have strict := S.strictB x xb out
  have hi := (memHigh G x).mp (S.bHigh xb)
  have val : G.degree x = 3 := by omega
  have prod := G.two_mul_trianglesAt_le_degree_product x
  rw [val] at prod
  omega

theorem cap (X : Nodes n) (k : Nat) (sub : X ⊆ actualHigh G)
    (bounds : ∀ x ∈ X, G.trianglesAt x ≤ k+1) : X.card ≤ k :=
  rankCapacity G _ X k S.C.unique S.C.floor sub bounds

theorem few : (flimsy G A B {p,q}).card + (flimsy G B A (anchors G {p,q} B)).card ≤ 2 := by
  let L := flimsy G A B {p,q}
  let R := flimsy G B A (anchors G {p,q} B)
  have la : L ⊆ A := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have rb : R ⊆ B := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have dis := S.cut.apart.mono la rb
  change L.card + R.card ≤ 2
  rw [← Finset.card_union_of_disjoint dis]
  apply S.cap _ 2
  · rw [←S.cut.cover]
    exact Finset.union_subset_union la rb
  · intro x h
    rcases Finset.mem_union.mp h with l | r
    · exact (S.rankA x l).2.2.2
    · exact (S.rankB x r).2.2.2

#print axioms total
#print axioms rankB
#print axioms few
end Formal384b.Anchored.Solo
