module

public import H11LinkRanksDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {F : Physical G}

structure Counter (G : Graph n) where
  F : Physical G
  A : Frame F
  f : Fin n
  fu : f ∈ F.U
  seven : (nbr G F.U f).card = 7
  x : Fin n
  y : Fin n
  xu : x ∈ F.U
  yu : y ∈ F.U
  xf : x ≠ f
  yf : y ≠ f
  xy : x ≠ y
  mx : G.adj x f ≠ true
  my : G.adj y f ≠ true
  xs : G.adj x F.s ≠ true
  ys : G.adj y F.s ≠ true
  cover : ∀ t ∈ F.U, t = f ∨ t = x ∨ t = y ∨ t ∈ nbr G F.U f
  no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7

theorem extract (A : Frame F) (f : Fin n) (fu : f ∈ F.U) (seven : degreeOn G F.U f = 7)
    (no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7) :
    Nonempty (Counter G) := by
  have many : 1 < (missed F f).card := by
    by_contra h
    exact no (originalOfAtMostOneMiss A f fu (by omega))
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp many
  let J := nbr G F.U f
  let T := F.U.erase f \ J
  have jr : J ⊆ F.U.erase f := by
    intro t ht
    obtain ⟨tu,ft⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_erase.mpr ⟨(edgeNe G ft).symm,tu⟩
  have card : T.card = 2 := by
    unfold T
    rw [Finset.card_sdiff_of_subset jr,Finset.card_erase_of_mem fu,F.ten,
      show J.card = 7 from seven]
  have sub : missed F f ⊆ T := by
    intro t ht
    obtain ⟨tr,none⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_sdiff.mpr ⟨tr,fun h => none
      (Or.inr ((G.symm _ _).trans (Finset.mem_filter.mp h).2))⟩
  have pair : T = {x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact sub hx
      · exact sub hy
    · simp [card,xy]
  obtain ⟨xr,xmiss⟩ := Finset.mem_filter.mp hx
  obtain ⟨yr,ymiss⟩ := Finset.mem_filter.mp hy
  obtain ⟨xf,xu⟩ := Finset.mem_erase.mp xr
  obtain ⟨yf,yu⟩ := Finset.mem_erase.mp yr
  refine ⟨⟨F,A,f,fu,seven,x,y,xu,yu,xf,yf,xy,fun e => xmiss (Or.inr e),
    fun e => ymiss (Or.inr e),fun e => xmiss (Or.inl e),fun e => ymiss (Or.inl e),?_,no⟩⟩
  intro t tu
  by_cases tf : t = f
  · exact Or.inl tf
  by_cases tj : t ∈ J
  · exact Or.inr (Or.inr (Or.inr tj))
  have tt : t ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨tf,tu⟩,tj⟩
  rw [pair] at tt
  simp only [Finset.mem_insert,Finset.mem_singleton] at tt
  exact Or.inr (tt.imp_right Or.inl)

namespace Counter
variable (B : Counter G)
abbrev s := B.F.s
abbrev H := insert B.s B.F.U
abbrev J := nbr G B.F.U B.f
abbrev N (t : Fin n) := nbr G B.J t
abbrev X := B.N B.x
abbrev Y := B.N B.y
def M := B.X ∪ B.Y
def R := B.J.filter (fun t => t ∉ B.M ∧ G.adj t B.s ≠ true)

def flip : Counter G where
  F := B.F
  A := B.A
  f := B.f
  fu := B.fu
  seven := B.seven
  x := B.y
  y := B.x
  xu := B.yu
  yu := B.xu
  xf := B.yf
  yf := B.xf
  xy := B.xy.symm
  mx := B.my
  my := B.mx
  xs := B.ys
  ys := B.xs
  cover := by
    intro t ht
    rcases B.cover t ht with tf | tx | ty | tj
    · exact Or.inl tf
    · exact Or.inr (Or.inr (Or.inl tx))
    · exact Or.inr (Or.inl ty)
    · exact Or.inr (Or.inr (Or.inr tj))
  no := B.no

theorem flipM : B.flip.M = B.M := Finset.union_comm _ _
theorem flipR : B.flip.R = B.R := by unfold R; rw [B.flipM] <;> rfl

theorem outF : B.f ∉ B.J := fun h => edgeNe G (Finset.mem_filter.mp h).2 rfl
theorem outX : B.x ∉ B.J := fun h => B.mx ((G.symm _ _).trans (Finset.mem_filter.mp h).2)
theorem outY : B.y ∉ B.J := B.flip.outX
theorem ju : B.J ⊆ B.F.U := Finset.filter_subset _ _
theorem nj (t : Fin n) : B.N t ⊆ B.J := Finset.filter_subset _ _
theorem mj : B.M ⊆ B.J := Finset.union_subset (B.nj _) (B.nj _)
theorem rj : B.R ⊆ B.J := Finset.filter_subset _ _
theorem rm (t : Fin n) (h : t ∈ B.R) : t ∉ B.M := (Finset.mem_filter.mp h).2.1
theorem rs (t : Fin n) (h : t ∈ B.R) : G.adj t B.s ≠ true := (Finset.mem_filter.mp h).2.2
theorem hitF (t : Fin n) (h : t ∈ B.J) : G.adj t B.f = true :=
  (G.symm _ _).trans (Finset.mem_filter.mp h).2
theorem hitX (t : Fin n) (h : t ∈ B.X) : G.adj t B.x = true :=
  (G.symm _ _).trans (Finset.mem_filter.mp h).2
theorem hitY (t : Fin n) (h : t ∈ B.Y) : G.adj t B.y = true := B.flip.hitX _ h

theorem exposed (t : Fin n) (tj : t ∈ B.J) (ns : G.adj t B.s ≠ true) :
    t ∈ B.X ∨ t ∈ B.Y ∨ t ∈ B.R := by
  by_cases h : t ∈ B.M
  · exact (Finset.mem_union.mp h).imp_right Or.inl
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨tj,h,ns⟩))

theorem room : B.R.card + B.M.card ≤ 7 := by
  have dj : Disjoint B.R B.M := Finset.disjoint_left.mpr (fun t ht => B.rm t ht)
  rw [← Finset.card_union_of_disjoint dj,← B.seven]
  exact Finset.card_le_card (Finset.union_subset B.rj B.mj)

theorem floor (t : Fin n) (tu : t ∈ B.F.U) : 2 ≤ G.trianglesAt t :=
  (rankFacts B.A).2.1 t tu

theorem diff (a b : Fin n) (au : a ∈ B.F.U) (bu : b ∈ B.F.U) (ab : a ≠ b) :
    G.trianglesAt a ≠ G.trianglesAt b := fun eq => ab ((rankFacts B.A).1 au bu eq)

theorem rank (t : Fin n) (tu : t ∈ B.F.U) : G.trianglesAt t = edgeCount G (nbr G B.H t) :=
  actualLinkEdges G B.H t (Finset.mem_insert.mpr (Or.inr tu)) (B.A.support t tu)

theorem cubic (t : Fin n) (tu : t ∈ B.F.U) (d : degreeOn G B.H t = 3) :
    2 ≤ G.trianglesAt t ∧ G.trianglesAt t ≤ 3 := by
  have p : 2 * G.trianglesAt t ≤ degreeOn G B.H t * (degreeOn G B.H t - 1) :=
    (rankFacts B.A).2.2 t tu
  rw [d] at p
  exact ⟨B.floor t tu,by omega⟩

theorem twoSlots (a b t : Fin n) (au : a ∈ B.F.U) (bu : b ∈ B.F.U) (tu : t ∈ B.F.U)
    (ab : a ≠ b) (ta : t ≠ a) (tb : t ≠ b)
    (da : degreeOn G B.H a = 3) (db : degreeOn G B.H b = 3) :
    4 ≤ G.trianglesAt t ∧ 4 ≤ degreeOn G B.H t := by
  obtain ⟨la,ua⟩ := B.cubic a au da
  obtain ⟨lb,ub⟩ := B.cubic b bu db
  have lt := B.floor t tu
  have dab := B.diff a b au bu ab
  have dta := B.diff t a tu au ta
  have dtb := B.diff t b tu bu tb
  have low : 3 ≤ degreeOn G B.H t := internalFloor B.A t tu
  refine ⟨by omega,?_⟩
  by_contra bad
  have upper := B.cubic t tu (by omega)
  omega

#print axioms twoSlots
end Counter
#print axioms extract
end Formal384b.H11SinglePendant.Seven
