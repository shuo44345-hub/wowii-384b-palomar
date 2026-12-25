module

public import HAnchorExchangeDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

theorem cardByRelation (U V : Nodes n) (R : Fin n → Fin n → Prop)
    (total : ∀ x ∈ U, ∃ y ∈ V, R x y)
    (single : ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ V, R x y → R z y → x = z) :
    U.card ≤ V.card := by
  have ex (x : U) : ∃ y : V, R x y := by
    obtain ⟨y,hy,h⟩ := total x x.property
    exact ⟨⟨y,hy⟩,h⟩
  let f : U → V := fun x => Classical.choose (ex x)
  have hit (x : U) : R x (f x) := Classical.choose_spec (ex x)
  apply Finset.card_le_card_of_injective (f := f)
  intro x z eq
  apply Subtype.ext
  exact single x x.property z z.property (f z) (f z).property (by rw [←eq]; exact hit x) (hit z)

namespace Solo
variable (S : Solo m G t p q A B)

def L (_ : Solo m G t p q A B) : Nodes n :=
  ({p,q} : Nodes n).filter (fun x => degreeOn G B x = 1)

noncomputable def X (_ : Solo m G t p q A B) : Nodes n :=
  anchors G {p,q} B

def T (_ : Solo m G t p q A B) : Nodes n :=
  B.filter (fun x => degreeOn G A x = 2)

def E : Nodes n := (A \ {p,q}).filter (fun x => ∃ z ∈ S.T, G.adj z x = true)

include S

theorem xb : S.X ⊆ B := fun _ h => ((anchorIff _ _ _ _).mp h).1
theorem tb : S.T ⊆ B := fun _ h => (Finset.mem_filter.mp h).1
theorem ea : S.E ⊆ A := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
theorem la : S.L ⊆ A := fun _ h => S.cut.left (Finset.mem_filter.mp h).1
theorem ep : S.E ⊆ A \ {p,q} := fun _ h => (Finset.mem_filter.mp h).1

theorem lSize : S.L.card ≤ 2 := (Finset.card_filter_le _ _).trans (by simp [S.ne])

theorem witness {z} (zX : z ∈ S.X) :
    ∃ x ∈ S.L, nbr G B x = {z} := by
  obtain ⟨_,x,xr,eq⟩ := (anchorIff _ _ _ _).mp zX
  have one : (nbr G B x).card = 1 := by rw [eq]; simp
  exact ⟨x,Finset.mem_filter.mpr ⟨xr,one⟩,eq⟩

theorem light {x} (xl : x ∈ S.L) {y} (yb : y ∈ B) (xy : G.adj x y = true) :
    y ∈ S.X := by
  obtain ⟨pin,one⟩ := Finset.mem_filter.mp xl
  have eq : nbr G B x = {y} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨yb,xy⟩))
      (show (nbr G B x).card ≤ ({y} : Nodes n).card by rw [Finset.card_singleton]; exact one.le)).symm
  exact (anchorIff G _ _ _).mpr ⟨yb,x,pin,eq⟩

theorem anchorPin {z} (zx : z ∈ S.X) : ∃ x ∈ ({p,q} : Nodes n), G.adj z x = true := by
  obtain ⟨x,xl,eq⟩ := S.witness zx
  have hit : z ∈ nbr G B x := by rw [eq]; simp
  exact ⟨x,(Finset.mem_filter.mp xl).1,(G.symm _ _).trans (Finset.mem_filter.mp hit).2⟩


theorem x_le_l : S.X.card ≤ S.L.card := by
  apply cardByRelation _ _ (fun z x => nbr G B x = {z}) (fun _ h => S.witness h)
  intro z _ w _ x _ ez ew
  exact Finset.singleton_injective (ez.symm.trans ew)

theorem e_le_t (stable : S.T ⊆ S.X) : S.E.card ≤ S.T.card := by
  apply cardByRelation _ _ (fun x z => G.adj z x = true) (fun _ h => (Finset.mem_filter.mp h).2)
  intro x hx y hy z hz zx zy
  by_contra ne
  exact S.anchorMiss x y z (Finset.mem_sdiff.mp (S.ep hx)).2 (Finset.mem_sdiff.mp (S.ep hy)).2
    (S.ea hx) (S.ea hy) ne (stable hz) (Finset.mem_filter.mp hz).2 zx zy

theorem a_thin (x : Fin n) (xa : x ∈ A) (off : x ∉ ({p,q} : Nodes n)) (xe : x ∉ S.E) :
    Thin G B x := by
  apply S.thinA x xa off
  intro z zb lo zx
  exact xe (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xa,off⟩,
    z,Finset.mem_filter.mpr ⟨zb,lo⟩,zx⟩)

theorem a_pool (x : Fin n) (xa : x ∈ A) (off : x ∉ ({p,q} : Nodes n)) (xe : x ∉ S.E) :
    Thin G (B \ S.T) x := by
  apply (S.a_thin x xa off xe).restrict
  intro z zb xz
  exact Finset.mem_sdiff.mpr ⟨zb,fun h => xe (Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨xa,off⟩,z,h,(G.symm _ _).trans xz⟩)⟩

theorem b_pool (z : Fin n) (zb : z ∈ B) (zx : z ∉ S.X) (thin : Thin G A z) :
    Thin G (A \ S.L) z := by
  apply thin.restrict
  intro x xa zx'
  exact Finset.mem_sdiff.mpr ⟨xa,fun h => zx (S.light h zb ((G.symm _ _).trans zx'))⟩

end Solo
#print axioms cardByRelation
#print axioms Solo.x_le_l
#print axioms Solo.e_le_t
#print axioms Solo.a_pool
#print axioms Solo.b_pool
end Formal384b.Anchored
