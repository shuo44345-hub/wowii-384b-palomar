module

public import H11StrictReserveDec12
public import H11NoOrdinaryDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant
variable {n : Nat}

theorem singleContact (G : Graph n) (a x : Fin n)
    (hx : x ∈ H11Reserve.touches G {a}) : G.adj a x = true := by
  obtain ⟨_,t,ht,e⟩ := Finset.mem_filter.mp hx
  have eq := Finset.mem_singleton.mp ht
  subst t
  exact e

theorem oneLow (G : Graph n) (sat : G.highCount + 2 ≤ triangleValueCount G)
    (a : Fin n) (two : G.degree a = 2)
    (free : (H11Reserve.touches G {a}).card + 10 ≤ G.highCount) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7 ∧ gammaTwo G ≤ n-7 := by
  have d (x : Fin n) (h : x ∈ ({a} : Nodes n)) : G.degree x = 2 := by
    rw [Finset.mem_singleton.mp h,two]
  have ind (x : Fin n) (h : x ∈ ({a} : Nodes n)) (y : Fin n) (k : y ∈ ({a} : Nodes n)) :
      G.adj x y ≠ true := by simp [Finset.mem_singleton.mp h,Finset.mem_singleton.mp k,G.loopless]
  obtain ⟨T,ok,sz,gm⟩ := strictReserve G sat {a} d ind free
  rw [Finset.card_singleton] at sz gm
  exact ⟨T,ok,sz,gm⟩

/-- This includes every mixed instance of an ordinary ear and a
two-tip pendant, and does not require the low edge to lie on a triangle. -/
theorem originalLowNeighbor (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (a b : Fin n) (da : G.degree a = 2) (db : G.degree b ≤ 2) (ab : G.adj a b = true) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7 ∧ gammaTwo G ≤ n-7 := by
  let R := H11Reserve.touches G {a}
  have out : b ∉ R := by
    intro br
    have hi := (memHigh G _).mp (Finset.mem_filter.mp br).1
    omega
  have le := degreeLower G a (insert b R) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | r
    · subst y; exact ab
    · exact singleContact G a y r)
  rw [Finset.card_insert_of_notMem out] at le
  apply oneLow G (by omega) a da
  change R.card + 10 ≤ G.highCount
  omega

theorem nativeLowNeighbor (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (a b : Fin n) (da : G.degree a = 2) (db : G.degree b ≤ 2) (ab : G.adj a b = true) :
    (∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7) ∧
      gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  obtain ⟨T,ok,sz,gm⟩ := originalLowNeighbor G q h a b da db ab
  exact ⟨⟨T,ok,sz⟩,by rw [q]; exact gm⟩

/-- Unconditional q=12,h=10 instance, no normalization or connectedness. -/
theorem nativeTwelve (G : Graph n) (q : triangleValueCount G = 12) (h : G.highCount = 10) :
    (∃ T : VertexSet n, Omittable G T ∧ cardinal T = 6) ∧
      gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  have empty : H11Reserve.touches G ∅ = ∅ := by simp [H11Reserve.touches]
  obtain ⟨T,ok,sz,gm⟩ := strictReserve G (by omega) ∅ (by simp) (by simp) (by rw [empty,h]; simp)
  rw [Finset.card_empty] at sz gm
  exact ⟨⟨T,ok,sz⟩,by rw [q]; exact gm⟩

/-- Unconditional q=14,h=12 instance, no normalization or connectedness. -/
theorem nativeFourteen (G : Graph n) (q : triangleValueCount G = 14) (h : G.highCount = 12) :
    (∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7) ∧
      gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  obtain ⟨a,_,_,d,_⟩ := H11Reserve.lowTriangle G (by omega)
  have le := degreeLower G a (H11Reserve.touches G {a}) (singleContact G a)
  obtain ⟨T,ok,sz,gm⟩ := oneLow G (by omega) a d (by omega)
  exact ⟨⟨T,ok,sz⟩,by rw [q]; exact gm⟩

#print axioms nativeLowNeighbor
#print axioms nativeTwelve
#print axioms nativeFourteen
end Formal384b.H11Strict
