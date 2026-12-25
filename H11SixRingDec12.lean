module

public import H11FreeCutDec12
public import H11OneMissDec12
public import H11TrueLinkDec12
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank

variable {n : Nat} {G : Graph n} {F : Physical G} {f : Fin n}

abbrev cyclic6 (i j : Fin 6) : Prop :=
  (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val

structure SixRing (F : Physical G) (f : Fin n) where
  point : Fin 6 → Fin n
  inj : Function.Injective point
  inside : ∀ i, point i ∈ F.U
  spoke : ∀ i, G.adj f (point i) = true
  edge : ∀ i j, cyclic6 i j → G.adj (point i) (point j) = true

namespace SixRing
variable (D : SixRing F f)

def rim := Finset.univ.image D.point
def side (k : Nat) := (Finset.univ.filter (fun i : Fin 6 => i.val % 2 = k)).image D.point

theorem six : D.rim.card = 6 := by
  unfold rim
  rw [Finset.card_image_of_injective _ D.inj,Finset.card_univ,Fintype.card_fin]

theorem spokes : D.rim ⊆ nbr G F.U f := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr ⟨D.inside i,D.spoke i⟩

theorem sides (k : Nat) : D.side k ⊆ F.U.erase f := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_erase.mpr ⟨(edgeNe G (D.spoke i)).symm,D.inside i⟩

theorem union : D.side 0 ∪ D.side 1 = D.rim := by
  ext x
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hl | hr
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hr
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  · intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    apply Finset.mem_union.mpr
    by_cases even : i.val % 2 = 0
    · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,even⟩,eq⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,eq⟩)

theorem apart : Disjoint (D.side 0) (D.side 1) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hy
  have ji := D.inj eq
  subst j
  have h0 := (Finset.mem_filter.mp hi).2
  have h1 := (Finset.mem_filter.mp hj).2
  omega

theorem pinVertices (k l : Nat) (opposite : k+l = 1) (x : Fin n) (hx : x ∈ D.side k) :
    Guards G F.s (D.side l) x := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have parity := (Finset.mem_filter.mp hi).2
  have localRule : ∀ i : Fin 6, ∃ a b : Fin 6, a ≠ b ∧ cyclic6 i a ∧ cyclic6 i b ∧
      a.val % 2 + i.val % 2 = 1 ∧ b.val % 2 + i.val % 2 = 1 := by decide
  obtain ⟨a,b,ab,ia,ib,pa,pb⟩ := localRule i
  exact ⟨D.point a,D.point b,fun eq => ab (D.inj eq),D.edge i a ia,D.edge i b ib,
    Or.inr (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩),
    Or.inr (Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩)⟩

theorem center (k : Nat) (hk : k ≤ 1) : Guards G F.s (D.side k) f := by
  have pair : ∃ i j : Fin 6, i ≠ j ∧ i.val % 2 = k ∧ j.val % 2 = k := by
    by_cases even : k = 0
    · subst k
      exact ⟨0,2,by decide⟩
    have odd : k = 1 := by omega
    subst k
    exact ⟨1,3,by decide⟩
  obtain ⟨i,j,ij,pi,pj⟩ := pair
  exact ⟨D.point i,D.point j,fun eq => ij (D.inj eq),D.spoke i,D.spoke j,
    Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pi⟩,rfl⟩),
    Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pj⟩,rfl⟩)⟩

/-- The one geometric exception to immediate cut completion. -/
structure Residual (D : SixRing F f) where
  w : Fin n
  x : Fin n
  y : Fin n
  wu : w ∈ F.U
  xu : x ∈ F.U
  yu : y ∈ F.U
  wf : G.adj f w = true
  xf : G.adj x f ≠ true
  yf : G.adj y f ≠ true
  xnf : x ≠ f
  ynf : y ≠ f
  xy : x ≠ y
  off : w ∉ D.rim
  ws : G.adj w F.s ≠ true
  xs : G.adj x F.s ≠ true
  ys : G.adj y F.s ≠ true
  cubic : degreeOn G (insert F.s F.U) w = 3
  cover : ∀ u ∈ F.U, u = f ∨ u = w ∨ u = x ∨ u = y ∨ u ∈ D.rim

theorem reduce (D : SixRing F f) (A : Frame F) (fu : f ∈ F.U) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7) ∨
      Nonempty D.Residual := by
  by_cases few : (missed F f).card ≤ 1
  · exact Or.inl (originalOfAtMostOneMiss A f fu few)
  have sparse : degreeOn G F.U f ≤ 7 := by
    by_contra h
    exact few (atMostOneOfDense F f fu (by omega))
  by_cases all : ∀ x ∈ F.U, x ≠ f → G.adj x f = true → G.adj x F.s ≠ true →
      degreeOn G (insert F.s F.U) x = 3 → x ∈ D.rim
  · left
    refine originalOfPinSplit A f fu
      ⟨D.side 0,D.side 1,D.sides 0,D.sides 1,D.apart,
        D.pinVertices 0 1 rfl,D.pinVertices 1 0 rfl,D.center 0 (by decide),D.center 1 (by decide),?_⟩
    intro x xu xf e no deg
    apply Finset.mem_union.mp
    rw [D.union]
    exact all x xu xf e no deg
  right
  have witness : ∃ w ∈ F.U, w ≠ f ∧ G.adj w f = true ∧ G.adj w F.s ≠ true ∧
      degreeOn G (insert F.s F.U) w = 3 ∧ w ∉ D.rim := by
    by_contra h
    apply all
    intro w wu wf edge ns d
    by_contra off
    exact h ⟨w,wu,wf,edge,ns,d,off⟩
  obtain ⟨w,wu,wf,edge,ws,cubic,off⟩ := witness
  have fw := (G.symm f w).trans edge
  have seven : (insert w D.rim).card = 7 := by
    rw [Finset.card_insert_of_notMem off,D.six]
  have wn : insert w D.rim ⊆ nbr G F.U f := by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | mem
    · subst t
      exact Finset.mem_filter.mpr ⟨wu,fw⟩
    · exact D.spokes mem
  have eqN : insert w D.rim = nbr G F.U f := Finset.eq_of_subset_of_card_le wn
    (by rw [seven]; exact sparse)
  have nr : nbr G F.U f ⊆ F.U.erase f := by
    intro t ht
    obtain ⟨tu,ft⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_erase.mpr ⟨(edgeNe G ft).symm,tu⟩
  let Z := (F.U.erase f) \ nbr G F.U f
  have size : Z.card = 2 := by
    unfold Z
    rw [Finset.card_sdiff_of_subset nr,Finset.card_erase_of_mem fu,F.ten,← eqN,seven]
  have mz : missed F f ⊆ Z := by
    intro t ht
    obtain ⟨tr,no⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_sdiff.mpr ⟨tr,fun hn => no (Or.inr
      ((G.symm t f).trans (Finset.mem_filter.mp hn).2))⟩
  have eqM : missed F f = Z := Finset.eq_of_subset_of_card_le mz (by omega)
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1 < (missed F f).card by omega)
  have allZ : Z = {x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mz hx
      · exact mz hy
    · simp [size,xy]
  obtain ⟨xr,xmiss⟩ := Finset.mem_filter.mp hx
  obtain ⟨yr,ymiss⟩ := Finset.mem_filter.mp hy
  obtain ⟨xf,xu⟩ := Finset.mem_erase.mp xr
  obtain ⟨yf,yu⟩ := Finset.mem_erase.mp yr
  refine ⟨⟨w,x,y,wu,xu,yu,fw,fun e => xmiss (Or.inr e),fun e => ymiss (Or.inr e),
    xf,yf,xy,off,ws,fun e => xmiss (Or.inl e),fun e => ymiss (Or.inl e),cubic,?_⟩⟩
  intro u hu
  by_cases uf : u = f
  · exact Or.inl uf
  by_cases un : u ∈ nbr G F.U f
  · rw [← eqN] at un
    rcases Finset.mem_insert.mp un with uw | ur
    · exact Or.inr (Or.inl uw)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ur)))
  have uz : u ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨uf,hu⟩,un⟩
  rw [allZ] at uz
  simp only [Finset.mem_insert,Finset.mem_singleton] at uz
  exact Or.inr (Or.inr (uz.imp_right Or.inl))

theorem fullRim (D : SixRing F f) (A : Frame F) (fu : f ∈ F.U)
    (sixN : degreeOn G F.U f ≤ 6) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  rcases D.reduce A fu with done | rest
  · exact done
  obtain ⟨R⟩ := rest
  have eq : D.rim = nbr G F.U f := Finset.eq_of_subset_of_card_le D.spokes
    (by rw [D.six]; exact sixN)
  have wn : R.w ∈ D.rim := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨R.wu,R.wf⟩
  exact False.elim (R.off wn)

#print axioms reduce
#print axioms fullRim
end SixRing
end Formal384b.H11SinglePendant
