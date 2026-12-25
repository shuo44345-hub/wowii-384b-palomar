module

public import H11CliqueChoiceDec12

@[expose] public section

namespace Formal384b.H11SinglePendant

open H11Rank

variable {n : Nat} {G : Graph n} {F : Physical G}

/-- A clique entirely among the nonhub high vertices. -/
structure SixClique (F : Physical G) where
  C : Finset (Fin n)
  sub : C ⊆ F.U
  six : C.card = 6
  complete : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true

namespace SixClique
variable (Q : SixClique F)

def E := F.U \ Q.C
def inside (x : Fin n) := Q.C.filter (fun y => G.adj x y = true)
def outside (x : Fin n) := (insert F.s Q.E).filter (fun y => G.adj x y = true)

theorem four : Q.E.card = 4 := by
  unfold E
  rw [Finset.card_sdiff_of_subset Q.sub,F.ten,Q.six]

theorem EU : Q.E ⊆ F.U := Finset.sdiff_subset

theorem disjointSide (x : Fin n) (hx : x ∈ insert F.s Q.E) : x ∉ Q.C := by
  rcases Finset.mem_insert.mp hx with eq | ext
  · exact fun h => F.hubOut (eq ▸ Q.sub h)
  · exact (Finset.mem_sdiff.mp ext).2

theorem degreeCap (x : Fin n) :
    degreeOn G (insert F.s F.U) x ≤ (Q.outside x).card + (Q.inside x).card := by
  have cover : ((insert F.s F.U).filter (fun y => G.adj x y = true)) ⊆
      Q.outside x ∪ Q.inside x := by
    intro y hy
    obtain ⟨yh,edge⟩ := Finset.mem_filter.mp hy
    by_cases yc : y ∈ Q.C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨yc,edge⟩))
    have ext : y ∈ insert F.s Q.E := by
      rcases Finset.mem_insert.mp yh with eq | yu
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨yu,yc⟩))
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ext,edge⟩))
  exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)

theorem oneLarge (A : Frame F) : ∃ x ∈ Q.E, 4 ≤ (Q.outside x).card + (Q.inside x).card := by
  by_contra no
  obtain ⟨inj,lb,prod⟩ := rankFacts A
  have small : Q.E.card ≤ 2 := by
    apply rankCapacity G F.U Q.E 2 inj lb Q.EU
    intro x hx
    have cap : (Q.outside x).card + (Q.inside x).card < 4 := by
      by_contra h
      exact no ⟨x,hx,by omega⟩
    have d := Q.degreeCap x
    have up := Nat.mul_le_mul (show degreeOn G (insert F.s F.U) x ≤ 3 by omega)
      (show degreeOn G (insert F.s F.U) x - 1 ≤ 2 by omega)
    have p := prod x (Q.EU hx)
    omega
  rw [Q.four] at small
  omega

def data (A : Frame F) : CliqueSelection.Lists n where
  E := Q.E
  C := Q.C
  L := Q.inside
  R := Q.outside
  four := Q.four
  six := Q.six
  inside := fun _ _ => Finset.filter_subset _ _
  symm := by
    intro x hx y _ hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr hx),
      (G.symm y x).trans (Finset.mem_filter.mp hy).2⟩
  degree := fun x hx => (internalFloor A x (Q.EU hx)).trans (Q.degreeCap x)
  large := Q.oneLarge A

theorem pairData (A : Frame F) :
    ∃ x ∈ Q.E, ∃ y ∈ Q.E, x ≠ y ∧ ∃ B ⊆ Q.C, B.card = 2 ∧
      2 ≤ ((Q.outside x).erase y).card + (Q.inside x ∩ B).card ∧
      2 ≤ ((Q.outside y).erase x).card + (Q.inside y ∩ B).card :=
  CliqueSelection.chooseTwo (Q.data A)

end SixClique

theorem collectedGuards (F : Physical G) (x : Fin n) (K T : Finset (Fin n))
    (two : 2 ≤ T.card) (ok : ∀ y ∈ T, G.adj x y = true ∧ (y = F.s ∨ y ∈ K)) :
    Guards G F.s K x := by
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
  exact ⟨a,b,ab,(ok a ha).1,(ok b hb).1,(ok a ha).2,(ok b hb).2⟩

theorem exteriorGuards (Q : SixClique F) (x y : Fin n) (K B : Finset (Fin n)) (bk : B ⊆ K)
    (kept : ∀ t ∈ Q.E, t ≠ x → t ≠ y → t ∈ K)
    (two : 2 ≤ ((Q.outside x).erase y).card + (Q.inside x ∩ B).card) :
    Guards G F.s K x := by
  have dj : Disjoint ((Q.outside x).erase y) (Q.inside x ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro t ht hb
    have ext := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1
    have cl := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).1
    exact Q.disjointSide t ext cl
  rw [← Finset.card_union_of_disjoint dj] at two
  apply collectedGuards F x K _ two
  intro t ht
  rcases Finset.mem_union.mp ht with ho | hi
  · obtain ⟨ty,tr⟩ := Finset.mem_erase.mp ho
    obtain ⟨side,edge⟩ := Finset.mem_filter.mp tr
    refine ⟨edge,?_⟩
    rcases Finset.mem_insert.mp side with eq | te
    · exact Or.inl eq
    · exact Or.inr (kept t te (edgeNe G edge).symm ty)
  · obtain ⟨tc,tb⟩ := Finset.mem_inter.mp hi
    exact ⟨(Finset.mem_filter.mp tc).2,Or.inr (bk tb)⟩

theorem originalOfSixClique (A : Frame F) (Q : SixClique F) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  obtain ⟨x,hx,y,hy,xy,B,bc,two,guardX,guardY⟩ := Q.pairData A
  let R := Q.E \ {x,y}
  let K := R ∪ B
  have re : R ⊆ Q.E := Finset.sdiff_subset
  have rk : R ⊆ K := fun _ h => Finset.mem_union.mpr (Or.inl h)
  have bk : B ⊆ K := fun _ h => Finset.mem_union.mpr (Or.inr h)
  have sub : K ⊆ F.U := Finset.union_subset (fun _ h => Q.EU (re h)) (fun _ h => Q.sub (bc h))
  have dj : Disjoint R B := Finset.disjoint_left.mpr
    (fun _ hr hb => (Finset.mem_sdiff.mp (re hr)).2 (bc hb))
  have remove : ({x,y} : Finset (Fin n)) ⊆ Q.E := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hx
    · exact hy
  have four : K.card = 4 := by
    unfold K
    rw [Finset.card_union_of_disjoint dj,two]
    unfold R
    rw [Finset.card_sdiff_of_subset remove,Q.four]
    simp [xy]
  have stable (t : Fin n) (te : t ∈ Q.E) (tx : t ≠ x) (ty : t ≠ y) : t ∈ K :=
    rk (Finset.mem_sdiff.mpr ⟨te,by simp [tx,ty]⟩)
  apply originalOfFourKeepers F K sub four
  intro t tu om
  by_cases tc : t ∈ Q.C
  · apply collectedGuards F t K B (by omega)
    intro u ub
    have ne : t ≠ u := fun eq => om (eq.symm ▸ bk ub)
    exact ⟨Q.complete t tc u (bc ub) ne,Or.inr (bk ub)⟩
  have te : t ∈ Q.E := Finset.mem_sdiff.mpr ⟨tu,tc⟩
  by_cases tx : t = x
  · subst t
    exact exteriorGuards Q x y K B bk stable guardX
  have ty : t = y := by
    by_contra off
    exact om (stable t te tx off)
  subst t
  exact exteriorGuards Q y x K B bk (fun u hu uy ux => stable u hu ux uy) guardY

theorem originalOfFiveInLink (A : Frame F) (f : Fin n) (fu : f ∈ F.U)
    (C : Finset (Fin n)) (cu : C ⊆ F.U) (five : C.card = 5)
    (link : ∀ x ∈ C, G.adj f x = true)
    (clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  have off : f ∉ C := fun h => edgeNe G (link f h) rfl
  refine originalOfSixClique A ⟨insert f C,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with eq | mem
    · exact eq.symm ▸ fu
    · exact cu mem
  · rw [Finset.card_insert_of_notMem off,five]
  · intro x hx y hy xy
    rcases Finset.mem_insert.mp hx with xf | xc
    · subst x
      rcases Finset.mem_insert.mp hy with yf | yc
      · exact False.elim (xy yf.symm)
      · exact link y yc
    · rcases Finset.mem_insert.mp hy with yf | yc
      · subst y
        exact (G.symm x f).trans (link x xc)
      · exact clique x xc y yc xy

theorem nativeSixClique (P : LoneTipPair G)
    (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (C : Finset (Fin n)) (sub : C ⊆ (actualHigh G).erase P.hub) (six : C.card = 6)
    (complete : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.adj x y = true) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  obtain ⟨S,ok,seven,gm⟩ := originalOfSixClique (frameOfLone P q h) ⟨C,sub,six,complete⟩
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms originalOfSixClique
#print axioms originalOfFiveInLink
#print axioms nativeSixClique
end Formal384b.H11SinglePendant
