module

public import H11NativeLonePairDec12

@[expose] public section

/-! Choosing two keepers in a six-clique after choosing two
exterior omissions. The only graph-specific input used here is
reciprocity of the exterior edge lists. -/
namespace Formal384b.H11SinglePendant.CliqueSelection
variable {n : Nat}

theorem eraseLoss (S : Finset (Fin n)) (x : Fin n) : S.card ≤ (S.erase x).card + 1 := by
  by_cases h : x ∈ S
  · rw [Finset.card_erase_of_mem h]
    omega
  · rw [Finset.erase_eq_of_notMem h]
    omega

/-- Spend up to two common neighbors first. Then either side's
remaining demand can be met separately, using only its own list. -/
theorem shareTwo (C L M : Finset (Fin n)) (lc : L ⊆ C) (mc : M ⊆ C)
    (room : 2 ≤ C.card) (a b : Nat) (left : 2 ≤ a + L.card) (right : 2 ≤ b + M.card)
    (budget : 2 ≤ a + b + (L ∩ M).card) :
    ∃ B ⊆ C, B.card = 2 ∧ 2 ≤ a + (L ∩ B).card ∧ 2 ≤ b + (M ∩ B).card := by
  let k := min 2 (L ∩ M).card
  obtain ⟨D,dm,dk⟩ := Finset.exists_subset_card_eq (show k ≤ (L ∩ M).card from min_le_right _ _)
  have dl : D ⊆ L := fun _ h => (Finset.mem_inter.mp (dm h)).1
  have dr : D ⊆ M := fun _ h => (Finset.mem_inter.mp (dm h)).2
  obtain ⟨X,xl,sx⟩ := Finset.exists_subset_card_eq
    (show 2 - (a+k) ≤ (L \ D).card by rw [Finset.card_sdiff_of_subset dl,dk]; omega)
  obtain ⟨Y,ym,sy⟩ := Finset.exists_subset_card_eq
    (show 2 - (b+k) ≤ (M \ D).card by rw [Finset.card_sdiff_of_subset dr,dk]; omega)
  have xL : X ⊆ L := fun _ h => (Finset.mem_sdiff.mp (xl h)).1
  have yM : Y ⊆ M := fun _ h => (Finset.mem_sdiff.mp (ym h)).1
  have small : (D ∪ (X ∪ Y)).card ≤ 2 := by
    have upper := Finset.card_union_le D (X ∪ Y)
    have both := Finset.card_union_le X Y
    unfold k at dk sx sy
    omega
  have fits : D ∪ (X ∪ Y) ⊆ C :=
    Finset.union_subset (fun _ h => lc (dl h))
      (Finset.union_subset (fun _ h => lc (xL h)) (fun _ h => mc (yM h)))
  obtain ⟨B,intoC,bc,size⟩ := Finset.exists_subsuperset_card_eq fits small room
  have db : D ⊆ B := fun _ h => intoC (Finset.mem_union.mpr (Or.inl h))
  have xb : X ⊆ B := fun _ h => intoC (Finset.mem_union.mpr
    (Or.inr (Finset.mem_union.mpr (Or.inl h))))
  have yb : Y ⊆ B := fun _ h => intoC (Finset.mem_union.mpr
    (Or.inr (Finset.mem_union.mpr (Or.inr h))))
  refine ⟨B,bc,size,?_,?_⟩
  · have dj : Disjoint X D := Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp (xl hx)).2)
    have sub : X ∪ D ⊆ L ∩ B :=
      Finset.union_subset (fun _ h => Finset.mem_inter.mpr ⟨xL h,xb h⟩)
        (fun _ h => Finset.mem_inter.mpr ⟨dl h,db h⟩)
    have lower := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dj,sx,dk] at lower
    omega
  · have dj : Disjoint Y D := Finset.disjoint_left.mpr (fun _ hy => (Finset.mem_sdiff.mp (ym hy)).2)
    have sub : Y ∪ D ⊆ M ∩ B :=
      Finset.union_subset (fun _ h => Finset.mem_inter.mpr ⟨yM h,yb h⟩)
        (fun _ h => Finset.mem_inter.mpr ⟨dr h,db h⟩)
    have lower := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dj,sy,dk] at lower
    omega

structure Lists (n : Nat) where
  E : Finset (Fin n)
  C : Finset (Fin n)
  L : Fin n → Finset (Fin n)
  R : Fin n → Finset (Fin n)
  four : E.card = 4
  six : C.card = 6
  inside : ∀ x ∈ E, L x ⊆ C
  symm : ∀ x ∈ E, ∀ y ∈ E, y ∈ R x → x ∈ R y
  degree : ∀ x ∈ E, 3 ≤ (R x).card + (L x).card
  large : ∃ x ∈ E, 4 ≤ (R x).card + (L x).card

variable (D : Lists n)

def Stuck : Prop :=
  ∀ x ∈ D.E, ∀ y ∈ D.E, x ≠ y →
    ((D.R x).erase y).card + ((D.R y).erase x).card + (D.L x ∩ D.L y).card ≤ 1

/-- Any two vertices with a nonempty exterior list must see one
another in a stuck configuration. Three such vertices are impossible. -/
theorem twoEmpty (weak : Stuck D) :
    ∃ i ∈ D.E, ∃ j ∈ D.E, i ≠ j ∧ (D.R i).card = 0 ∧ (D.R j).card = 0 := by
  let P := D.E.filter (fun x => 0 < (D.R x).card)
  have sub : P ⊆ D.E := Finset.filter_subset _ _
  have link (x : Fin n) (hx : x ∈ P) (y : Fin n) (hy : y ∈ P) (xy : x ≠ y) : y ∈ D.R x := by
    by_contra out
    have rev : x ∉ D.R y := fun h => out (D.symm y (sub hy) x (sub hx) h)
    have cap := weak x (sub hx) y (sub hy) xy
    rw [Finset.erase_eq_of_notMem out,Finset.erase_eq_of_notMem rev] at cap
    have px := (Finset.mem_filter.mp hx).2
    have py := (Finset.mem_filter.mp hy).2
    omega
  have small : P.card ≤ 2 := by
    by_contra big
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp (show 2 < P.card by omega)
    have xpay : z ∈ (D.R x).erase y := Finset.mem_erase.mpr ⟨yz.symm,link x hx z hz xz⟩
    have ypay : z ∈ (D.R y).erase x := Finset.mem_erase.mpr ⟨xz.symm,link y hy z hz yz⟩
    have px := Finset.card_pos.mpr ⟨z,xpay⟩
    have py := Finset.card_pos.mpr ⟨z,ypay⟩
    have cap := weak x (sub hx) y (sub hy) xy
    omega
  have enough : 1 < (D.E \ P).card := by
    rw [Finset.card_sdiff_of_subset sub,D.four]
    omega
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp enough
  have zero (x : Fin n) (hx : x ∈ D.E \ P) : (D.R x).card = 0 := by
    obtain ⟨xe,xp⟩ := Finset.mem_sdiff.mp hx
    by_contra pos
    exact xp (Finset.mem_filter.mpr ⟨xe,by omega⟩)
  exact ⟨i,(Finset.mem_sdiff.mp hi).1,j,(Finset.mem_sdiff.mp hj).1,ij,zero i hi,zero j hj⟩

/-- Two empty exterior rows occupy at least five clique positions.
Every other row x can then spend at most one clique neighbor outside
their union and at most 1-|R x| inside each of their two lists. -/
theorem compressed (weak : Stuck D)
    (i j : Fin n) (hi : i ∈ D.E) (hj : j ∈ D.E) (ij : i ≠ j)
    (ei : (D.R i).card = 0) (ej : (D.R j).card = 0)
    (x : Fin n) (hx : x ∈ D.E) (xi : x ≠ i) (xj : x ≠ j) :
    (D.R x).card = 0 ∧ (D.R x).card + (D.L x).card ≤ 3 := by
  have ni : i ∉ D.R x := by
    intro h
    have rev := D.symm x hx i hi h
    rw [Finset.card_eq_zero.mp ei] at rev
    exact Finset.notMem_empty x rev
  have nj : j ∉ D.R x := by
    intro h
    have rev := D.symm x hx j hj h
    rw [Finset.card_eq_zero.mp ej] at rev
    exact Finset.notMem_empty x rev
  have ci := weak x hx i hi xi
  have cj := weak x hx j hj xj
  rw [Finset.erase_eq_of_notMem ni] at ci
  rw [Finset.erase_eq_of_notMem nj] at cj
  have cij := weak i hi j hj ij
  have di := D.degree i hi
  have dj := D.degree j hj
  have dx := D.degree x hx
  have size := Finset.card_union_add_card_inter (D.L i) (D.L j)
  have cover := Finset.card_union_add_card_inter (D.L x) (D.L i ∪ D.L j)
  rw [Finset.inter_union_distrib_left] at cover
  have overlap := Finset.card_union_le (D.L x ∩ D.L i) (D.L x ∩ D.L j)
  have cap := Finset.card_le_card (Finset.union_subset (D.inside x hx)
    (Finset.union_subset (D.inside i hi) (D.inside j hj)))
  rw [D.six] at cap
  omega

theorem notStuck : ¬ Stuck D := by
  intro weak
  obtain ⟨i,hi,j,hj,ij,ei,ej⟩ := twoEmpty D weak
  have zero (x : Fin n) (hx : x ∈ D.E) : (D.R x).card = 0 := by
    by_cases xi : x = i
    · exact xi.symm ▸ ei
    by_cases xj : x = j
    · exact xj.symm ▸ ej
    exact (compressed D weak i j hi hj ij ei ej x hx xi xj).1
  obtain ⟨x,hx,large⟩ := D.large
  have room : 1 < (D.E.erase x).card := by rw [Finset.card_erase_of_mem hx,D.four]; decide
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp room
  obtain ⟨ax,ae⟩ := Finset.mem_erase.mp ha
  obtain ⟨bx,be⟩ := Finset.mem_erase.mp hb
  have cap := (compressed D weak a b ae be ab (zero a ae) (zero b be) x hx ax.symm bx.symm).2
  omega

theorem chooseTwo :
    ∃ x ∈ D.E, ∃ y ∈ D.E, x ≠ y ∧ ∃ B ⊆ D.C, B.card = 2 ∧
      2 ≤ ((D.R x).erase y).card + (D.L x ∩ B).card ∧
      2 ≤ ((D.R y).erase x).card + (D.L y ∩ B).card := by
  by_contra no
  apply notStuck D
  intro x hx y hy xy
  by_contra enough
  have dx := D.degree x hx
  have dy := D.degree y hy
  have lx := eraseLoss (D.R x) y
  have ly := eraseLoss (D.R y) x
  exact no ⟨x,hx,y,hy,xy,shareTwo D.C (D.L x) (D.L y) (D.inside x hx)
    (D.inside y hy) (by rw [D.six]; decide) ((D.R x).erase y).card ((D.R y).erase x).card
    (by omega) (by omega) (by omega)⟩

#print axioms shareTwo
#print axioms chooseTwo
end Formal384b.H11SinglePendant.CliqueSelection
