module

public import H11DominatingPairDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n}

/-- There is just one pair of degree-two tips. All other vertices
outside H can have degree zero or one; their adjacencies are unrestricted. -/
structure LoneTipPair (G : Graph n) where
  hub : Fin n
  tip : Fin n
  mate : Fin n
  high : 3 ≤ G.degree hub
  dTip : G.degree tip = 2
  dMate : G.degree mate = 2
  edgeHub : G.adj tip hub = true
  edgeMate : G.adj tip mate = true
  edgeMateHub : G.adj mate hub = true
  onlyTwo : ∀ y, G.degree y = 2 → y = tip ∨ y = mate

def actualHigh (G : Graph n) : Finset (Fin n) :=
  ((List.finRange n).filter G.high).toFinset

theorem actualHighCard (G : Graph n) : (actualHigh G).card = G.highCount :=
  List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange n))

theorem memHigh (G : Graph n) (y : Fin n) : y ∈ actualHigh G ↔ 3 ≤ G.degree y := by
  simp [actualHigh,Graph.high]

theorem edgeNe (G : Graph n) {x y : Fin n} (e : G.adj x y = true) : x ≠ y := by
  intro eq
  subst y
  simp [G.loopless] at e

theorem degreeLower (G : Graph n) (x : Fin n) (T : Finset (Fin n))
    (edges : ∀ y ∈ T, G.adj x y = true) : T.card ≤ G.degree x := by
  let L := (List.finRange n).filter (G.adj x)
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  change T.card ≤ L.length
  rw [← List.toFinset_card_of_nodup nd]
  apply Finset.card_le_card
  intro y hy
  simp [L,edges y hy]

theorem degreeAtLeastThree (G : Graph n) (y a b c : Fin n)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ya : G.adj y a = true) (yb : G.adj y b = true) (yc : G.adj y c = true) :
    3 ≤ G.degree y := by
  have count : ({a,b,c} : Finset (Fin n)).card = 3 := by simp [ab,ac,bc]
  rw [← count]
  apply degreeLower
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ya
  · exact yb
  · exact yc

/-- Real triangle support follows from the degree pattern, without a
triangle-count transfer oracle or a hypothesis on the leaf's location. -/
theorem supportedOfLone (P : LoneTipPair G) (x : Fin n)
    (high : 3 ≤ G.degree x) (off : x ≠ P.hub) : Supported G (actualHigh G) x := by
  intro y z xy xz yz
  have yx := (G.symm y x).trans xy
  have xnz := edgeNe G xz
  have two : 2 ≤ G.degree y := by
    have count : ({x,z} : Finset (Fin n)).card = 2 := by simp [xnz]
    rw [← count]
    apply degreeLower
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact yx
    · exact yz
  apply (memHigh G y).mpr
  by_cases upper : 3 ≤ G.degree y
  · exact upper
  have notTip : x ≠ P.tip := by
    intro h
    rw [h,P.dTip] at high
    omega
  have notMate : x ≠ P.mate := by
    intro h
    rw [h,P.dMate] at high
    omega
  rcases P.onlyTwo y (by omega) with ht | hm
  · subst y
    exact degreeAtLeastThree G P.tip x P.hub P.mate off notMate
      (edgeNe G P.edgeMateHub).symm yx P.edgeHub P.edgeMate
  · subst y
    exact degreeAtLeastThree G P.mate x P.hub P.tip off notTip
      (edgeNe G P.edgeHub).symm yx P.edgeMateHub ((G.symm _ _).trans P.edgeMate)

def physicalOfLone (P : LoneTipPair G) (h : G.highCount = 11) : Physical G where
  U := (actualHigh G).erase P.hub
  s := P.hub
  tip := P.tip
  mate := P.mate
  ten := by
    rw [Finset.card_erase_of_mem ((memHigh G P.hub).mpr P.high),actualHighCard,h]
  hubOut := Finset.notMem_erase _ _
  tipOut := by
    intro ht
    have high := (memHigh G P.tip).mp (Finset.mem_erase.mp ht).2
    rw [P.dTip] at high
    omega
  mateOut := by
    intro hm
    have high := (memHigh G P.mate).mp (Finset.mem_erase.mp hm).2
    rw [P.dMate] at high
    omega
  hubTip := (edgeNe G P.edgeHub).symm
  mateTip := (edgeNe G P.edgeMate).symm
  distinctGuards := (edgeNe G P.edgeMateHub).symm
  tipHubEdge := P.edgeHub
  tipMateEdge := P.edgeMate

theorem loneHigh (P : LoneTipPair G) (h : G.highCount = 11) :
    insert (physicalOfLone P h).s (physicalOfLone P h).U = actualHigh G :=
  Finset.insert_erase ((memHigh G _).mpr P.high)

theorem frameOfLone (P : LoneTipPair G) (q : triangleValueCount G = 13)
    (h : G.highCount = 11) : Frame (physicalOfLone P h) := by
  refine ⟨q,?_,?_⟩
  · intro y hy
    rw [loneHigh P h,memHigh] at hy
    omega
  · intro x hx
    rw [loneHigh P h]
    obtain ⟨off,xin⟩ := Finset.mem_erase.mp hx
    exact supportedOfLone P x ((memHigh G _).mp xin) off

/-- Fully native graph statement. Neither a physical presentation,
a supplied rank table nor prearranged guards are premises. -/
theorem nativeDominatingPair (P : LoneTipPair G)
    (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (f : Fin n) (fh : 3 ≤ G.degree f) (off : f ≠ P.hub)
    (dom : ∀ x, 3 ≤ G.degree x → x ≠ P.hub → x ≠ f →
      G.adj x P.hub = true ∨ G.adj x f = true) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have A := frameOfLone P q h
  have fu : f ∈ (physicalOfLone P h).U :=
    Finset.mem_erase.mpr ⟨off,(memHigh G f).mpr fh⟩
  have dd : ∀ x ∈ (physicalOfLone P h).U, x ≠ f →
      G.adj x (physicalOfLone P h).s = true ∨ G.adj x f = true := by
    intro x hx xf
    obtain ⟨xs,xh⟩ := Finset.mem_erase.mp hx
    exact dom x ((memHigh G _).mp xh) xs xf
  obtain ⟨S,ok,seven,gm⟩ := originalOfDominatingPair A f fu dd
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms supportedOfLone
#print axioms frameOfLone
#print axioms nativeDominatingPair
end Formal384b.H11SinglePendant
