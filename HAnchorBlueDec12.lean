module

public import HAnchorPoolsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}

/-- A single free fragile site f on B, g its only B neighbor;
A has no free fragile point. -/
structure Blue (S : Solo m G t p q A B) (f g : Fin n) : Prop where
  zero : (flimsy G A B {p,q}).card = 0
  single : flimsy G B A (anchors G {p,q} B) = {f}
  mate : nbr G B f = {g}

theorem Solo.blue (S : Solo m G t p q A B)
    (zero : (flimsy G A B {p,q}).card = 0)
    (one : (flimsy G B A (anchors G {p,q} B)).card = 1) :
    ∃ f g, Blue S f g := by
  obtain ⟨f,ef⟩ := Finset.card_eq_one.mp one
  have mem : f ∈ flimsy G B A (anchors G {p,q} B) := by rw [ef]; simp
  have d : (nbr G B f).card = 1 := (S.rankB f mem).1
  obtain ⟨g,mate⟩ := Finset.card_eq_one.mp d
  exact ⟨f,g,zero,ef,mate⟩

namespace Blue
variable (F : Blue S f g)

def R (_ : Blue S f g) : Nodes n := nbr G A f
def K (_ : Blue S f g) : Nodes n := S.T.erase f
noncomputable def V (_ : Blue S f g) : Nodes n := (B \ S.X).erase g
def pool : Nodes n := (A \ S.L) \ F.R

include F
theorem ff : f ∈ flimsy G B A (anchors G {p,q} B) := by rw [F.single]; simp
theorem fb : f ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp F.ff).1).1
theorem fx : f ∉ S.X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp F.ff).1).2
theorem fLow : G.trianglesAt f ≤ 3 := (S.rankB f F.ff).2.2.2
theorem fA : degreeOn G A f = 2 := (S.rankB f F.ff).2.1
theorem fB : degreeOn G B f = 1 := (S.rankB f F.ff).1
theorem ft : f ∈ S.T := Finset.mem_filter.mpr ⟨F.fb,F.fA⟩
theorem gHit : g ∈ nbr G B f := by rw [F.mate]; simp
theorem gb : g ∈ B := (Finset.mem_filter.mp F.gHit).1
theorem fg : G.adj f g = true := (Finset.mem_filter.mp F.gHit).2
theorem ne : f ≠ g := edgeNe G F.fg
theorem fv : f ∈ F.V := Finset.mem_erase.mpr ⟨F.ne,Finset.mem_sdiff.mpr ⟨F.fb,F.fx⟩⟩
theorem vb : F.V ⊆ B := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).1
theorem vx {z} (zv : z ∈ F.V) : z ∉ S.X :=
  (Finset.mem_sdiff.mp (Finset.mem_erase.mp zv).2).2
theorem vg {z} (zv : z ∈ F.V) : z ≠ g := (Finset.mem_erase.mp zv).1
theorem vf {z} (zv : z ∈ F.V) : G.adj f z ≠ true := by
  intro e
  have h : z ∈ nbr G B f := Finset.mem_filter.mpr ⟨F.vb zv,e⟩
  rw [F.mate,Finset.mem_singleton] at h
  exact F.vg zv h
theorem thin {z} (zb : z ∈ B) (zx : z ∉ S.X) : Thin G A z := S.quiet F.zero z zb zx
theorem vt {z} (zv : z ∈ F.V) : Thin G A z := F.thin (F.vb zv) (F.vx zv)
theorem vpool {z} (zv : z ∈ F.V) : Thin G (A \ S.L) z :=
  S.b_pool _ (F.vb zv) (F.vx zv) (F.vt zv)

theorem rSize : F.R.card = 2 := F.fA
theorem ra : F.R ⊆ A := Finset.filter_subset _ _
theorem rl : F.R ⊆ A \ S.L := by
  intro x h
  obtain ⟨xa,fx⟩ := Finset.mem_filter.mp h
  exact Finset.mem_sdiff.mpr ⟨xa,fun xl => F.fx (S.light xl F.fb ((G.symm _ _).trans fx))⟩
theorem rExposed {x} (xr : x ∈ F.R) (xp : x ∉ ({p,q} : Nodes n)) : x ∈ S.E :=
  Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨F.ra xr,xp⟩,f,F.ft,(Finset.mem_filter.mp xr).2⟩
theorem poolSize : F.pool.card + S.L.card + 1 = m := by
  have le := Finset.card_sdiff_add_card_eq_card S.la
  rw [S.aSize] at le
  have size : F.pool.card + F.R.card = (A \ S.L).card :=
    Finset.card_sdiff_add_card_eq_card F.rl
  rw [F.rSize] at size
  omega
theorem kt : F.K ⊆ S.T := Finset.erase_subset _ _
theorem kx : F.K ⊆ S.X := by
  intro z zk
  by_contra zx
  have zt := F.kt zk
  have h : z ∈ flimsy G B A (anchors G {p,q} B) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨S.tb zt,zx⟩,(Finset.mem_filter.mp zt).2⟩
  rw [F.single,Finset.mem_singleton] at h
  exact (Finset.mem_erase.mp zk).1 h
theorem kSize : F.K.card + 1 = S.T.card := by
  have pos := Finset.card_pos.mpr ⟨f,F.ft⟩
  unfold K
  rw [Finset.card_erase_of_mem F.ft]
  omega

theorem uncovered : (S.E \ F.R).card ≤ F.K.card := by
  apply cardByRelation _ _ (fun x z => G.adj z x = true)
  · intro x hx
    obtain ⟨xe,xr⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨_,z,zt,zx⟩ := Finset.mem_filter.mp xe
    have ne : z ≠ f := by
      intro eq
      subst z
      exact xr (Finset.mem_filter.mpr ⟨S.ea xe,zx⟩)
    exact ⟨z,Finset.mem_erase.mpr ⟨ne,zt⟩,zx⟩
  · intro x hx y hy z zk zx zy
    have xe := (Finset.mem_sdiff.mp hx).1
    have ye := (Finset.mem_sdiff.mp hy).1
    by_contra ne
    exact S.anchorMiss x y z (Finset.mem_sdiff.mp (S.ep xe)).2
      (Finset.mem_sdiff.mp (S.ep ye)).2 (S.ea xe) (S.ea ye) ne
      (F.kx zk) (Finset.mem_filter.mp (F.kt zk)).2 zx zy

theorem exposed : S.E.card ≤ F.K.card + 2 := by
  have sub : S.E ⊆ (S.E \ F.R) ∪ F.R := by
    intro x xe
    by_cases hit : x ∈ F.R
    · exact Finset.mem_union.mpr (Or.inr hit)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨xe,hit⟩))
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [F.rSize] at le
  have cap := F.uncovered
  omega

end Blue
#print axioms Solo.blue
#print axioms Blue.poolSize
#print axioms Blue.uncovered
#print axioms Blue.exposed
end Formal384b.Anchored
