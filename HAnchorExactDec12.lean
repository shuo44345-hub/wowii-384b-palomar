module

public import HAnchorBlueFinalDec12
public import HAnchorSingleFinal

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

namespace Solo
variable (S : Solo m G t p q A B)

noncomputable def brittle (_ : Solo m G t p q A B) : Nodes n :=
  flimsy G A B {p,q} ∪ flimsy G B A (anchors G {p,q} B)

include S

theorem exactlyTwo :
    (flimsy G A B {p,q}).card + (flimsy G B A (anchors G {p,q} B)).card = 2 := by
  have le := S.few
  by_contra notTwo
  by_cases a : (flimsy G A B {p,q}).card = 0
  · by_cases b : (flimsy G B A (anchors G {p,q} B)).card = 0
    · exact S.noClear a b
    · exact S.singleB a (by omega)
  · exact S.singleA (by omega) (by omega)

theorem brittleSize : S.brittle.card = 2 := by
  have la : flimsy G A B {p,q} ⊆ A :=
    fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  have rb : flimsy G B A (anchors G {p,q} B) ⊆ B :=
    fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  unfold brittle
  rw [Finset.card_union_of_disjoint (S.cut.apart.mono la rb)]
  exact S.exactlyTwo

theorem brittleFacts (w : Fin n) (h : w ∈ S.brittle) :
    w ∈ actualHigh G ∧ w ∉ ({p,q} : Nodes n) ∧ G.degree w = 3 ∧ G.trianglesAt w ≤ 3 := by
  rcases Finset.mem_union.mp h with a | b
  · obtain ⟨wa,wp⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp a).1
    exact ⟨S.aHigh wa,wp,(S.rankA w a).2.2⟩
  · have wb := (Finset.mem_sdiff.mp (Finset.mem_filter.mp b).1).1
    exact ⟨S.bHigh wb,S.bOff wb,(S.rankB w b).2.2⟩

theorem heavy (w : Fin n) (wh : w ∈ actualHigh G)
    (wa : w ∉ flimsy G A B {p,q}) (wb : w ∉ flimsy G B A (anchors G {p,q} B)) :
    4 ≤ G.trianglesAt w := by
  have out : w ∉ S.brittle := fun h => (Finset.mem_union.mp h).elim wa wb
  by_contra low
  have sub : insert w S.brittle ⊆ actualHigh G :=
    Finset.insert_subset wh (fun _ h => (S.brittleFacts _ h).1)
  have cap := S.cap _ 2 sub (by
    intro x hx
    rcases Finset.mem_insert.mp hx with e | h
    · subst x; omega
    · exact (S.brittleFacts x h).2.2.2)
  rw [Finset.card_insert_of_notMem out,S.brittleSize] at cap
  omega

theorem rootHeavy (w : Fin n) (wp : w ∈ ({p,q} : Nodes n)) : 4 ≤ G.trianglesAt w := by
  apply S.heavy w (S.aHigh (S.cut.left wp))
  · exact fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 wp
  · exact fun h => S.cut.toRule.out (S.cut.left wp)
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1

theorem lightBound : S.L.card ≤ 1 := by
  by_contra many
  have le := S.lSize
  obtain ⟨x,xl,r⟩ := S.stalledRank (by omega)
  have low := S.rootHeavy x (Finset.mem_filter.mp xl).1
  omega

theorem ranks23 :
    ∃ x ∈ S.brittle, ∃ y ∈ S.brittle, G.trianglesAt x = 2 ∧ G.trianglesAt y = 3 := by
  obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp S.brittleSize
  have hx : x ∈ S.brittle := by rw [eq]; simp
  have hy : y ∈ S.brittle := by rw [eq]; simp
  obtain ⟨xh,_,_,xl⟩ := S.brittleFacts x hx
  obtain ⟨yh,_,_,yl⟩ := S.brittleFacts y hy
  have x2 := S.C.floor x xh
  have y2 := S.C.floor y yh
  have diff : G.trianglesAt x ≠ G.trianglesAt y := fun e => ne (S.C.unique xh yh e)
  by_cases two : G.trianglesAt x = 2
  · exact ⟨x,hx,y,hy,two,by omega⟩
  · exact ⟨y,hy,x,hx,by omega,by omega⟩

end Solo
#print axioms Solo.exactlyTwo
#print axioms Solo.heavy
#print axioms Solo.lightBound
#print axioms Solo.ranks23
end Formal384b.Anchored
