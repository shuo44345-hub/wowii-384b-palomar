module

public import H11FrameHubDec12

@[expose] public section

/-! The complete physical frame. No constraint is placed on the
number of degree-two vertices, or on the number of triangles at s. -/
namespace Formal384b.H11SinglePendant
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {F : Physical G}

theorem originalOfFrame (A : Frame F) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  by_cases small : (unpaid F).card ≤ 5
  · exact originalOfAtMostFiveUnpaid A small
  have few : (paid F).card ≤ 4 := by
    unfold paid
    rw [Finset.card_sdiff_of_subset (unpaidIn F),F.ten]
    omega
  by_contra no
  let H := insert F.s F.U
  have eleven : H.card = 11 := by
    unfold H
    rw [Finset.card_insert_of_notMem F.hubOut,F.ten]
  obtain ⟨inj,low⟩ := separation G H (by rw [eleven,A.q]) A.low
  have hub : G.trianglesAt F.s = edgeCount G (nbr G H F.s) + bit G F.s F.mate := A.extraHub no
  have one := bitLe G F.s F.mate
  have bound : G.trianglesAt F.s ≤ 7 := by
    have eq := A.extraHub no
    rw [Frame.paidNeighbors F] at eq
    have cap := edgeBound G (paid F)
    have prod := Nat.mul_le_mul few (show (paid F).card - 1 ≤ 3 by omega)
    omega
  have high (x : Fin n) (xh : x ∈ H) : G.trianglesAt x ≤ 12 := by
    rcases Finset.mem_insert.mp xh with xs | xu
    · subst x
      omega
    · exact residualTwelve A no few x xu
  have total := rankSum77 G H eleven inj low high
  obtain ⟨t,hand⟩ := triangleHandshake G H
  have eq : (∑ x ∈ F.U, G.trianglesAt x) = ∑ x ∈ F.U, edgeCount G (nbr G H x) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact actualLinkEdges G H x (Finset.mem_insert.mpr (Or.inr hx)) (A.support x hx)
  have lhs : G.trianglesAt F.s + (∑ x ∈ F.U, G.trianglesAt x) = 77 := by
    unfold H at total
    rwa [Finset.sum_insert F.hubOut] at total
  have rhs : edgeCount G (nbr G H F.s) + (∑ x ∈ F.U, edgeCount G (nbr G H x)) = 3*t := by
    change (∑ x ∈ insert F.s F.U, edgeCount G (nbr G H x)) = 3*t at hand
    rwa [Finset.sum_insert F.hubOut] at hand
  omega

/-- Original-graph entry point. Besides q=13, h=11 it needs a low
chain s-a-b and says that every high vertex incident to a triangle
through a degree-two vertex is s. No other low vertex is excluded. -/
theorem nativeLowChain (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (s a b : Fin n) (sh : 3 ≤ G.degree s) (al : G.degree a ≤ 2) (bl : G.degree b ≤ 2)
    (as' : G.adj a s = true) (ab : G.adj a b = true)
    (only : ∀ x y z, 3 ≤ G.degree x → G.degree y = 2 →
      G.adj x y = true → G.adj x z = true → G.adj y z = true → x = s) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
      gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have hs : s ∈ actualHigh G := (memHigh G _).mpr sh
  have an : a ∉ actualHigh G := by rw [memHigh]; omega
  have bn : b ∉ actualHigh G := by rw [memHigh]; omega
  have sb : s ≠ b := fun e => bn (e ▸ hs)
  let F : Physical G := {
    U := (actualHigh G).erase s
    s := s
    tip := a
    mate := b
    ten := by rw [Finset.card_erase_of_mem hs,actualHighCard,h]
    hubOut := Finset.notMem_erase _ _
    tipOut := fun h => an (Finset.mem_erase.mp h).2
    mateOut := fun h => bn (Finset.mem_erase.mp h).2
    hubTip := (edgeNe G as').symm
    mateTip := (edgeNe G ab).symm
    distinctGuards := sb
    tipHubEdge := as'
    tipMateEdge := ab }
  have eq : insert F.s F.U = actualHigh G := Finset.insert_erase hs
  have frame : Frame F := by
    refine ⟨q,?_,?_⟩
    · intro y hy
      rw [eq,memHigh] at hy
      omega
    · intro x hx
      obtain ⟨xs,xhigh⟩ := Finset.mem_erase.mp hx
      rw [eq]
      intro y z xy xz yz
      apply (memHigh G _).mpr
      by_contra small
      have count : 2 ≤ G.degree y := by
        have card : ({x,z} : Finset (Fin n)).card = 2 := by simp [edgeNe G xz]
        rw [← card]
        apply degreeLower
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (G.symm _ _).trans xy
        · exact yz
      exact xs (only x y z ((memHigh G _).mp xhigh) (by omega) xy xz yz)
  obtain ⟨S,ok,seven,gm⟩ := originalOfFrame frame
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms originalOfFrame
#print axioms nativeLowChain
end Formal384b.H11SinglePendant
