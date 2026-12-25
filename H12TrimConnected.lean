module

public import H12TrimRigid

@[expose] public section

namespace Formal384b.H12Trim
open H11Rank (Supported)
variable {n : Nat} {G : Graph n} {H : Finset (Fin n)}

/-- The positive distinct ranks preclude even two components. Both
    nonempty pieces of a separation would have at least six vertices,
    forcing 6+6 and hence at most ten triangles through any site. -/
theorem Rigid.reachable (A : Rigid G H) (twelve : H.card = 12)
    (x : Fin n) (hx : x ∈ H) (y : Fin n) (hy : y ∈ H) : Reach G x y := by
  classical
  by_contra no
  let B := H.filter (fun z => Reach G x z)
  let C := H \ B
  have bs : B ⊆ H := Finset.filter_subset _ _
  have cs : C ⊆ H := Finset.sdiff_subset
  have xb : x ∈ B := Finset.mem_filter.mpr ⟨hx,Reach.refl _⟩
  have yc : y ∈ C := Finset.mem_sdiff.mpr ⟨hy,fun h => no (Finset.mem_filter.mp h).2⟩
  have Left : Rigid G B := by
    apply A.part B bs
    intro u ub v vh uv
    exact Finset.mem_filter.mpr ⟨vh,Reach.step (Finset.mem_filter.mp ub).2 uv⟩
  have Right : Rigid G C := by
    apply A.part C cs
    intro u uc v vh uv
    obtain ⟨uh,off⟩ := Finset.mem_sdiff.mp uc
    refine Finset.mem_sdiff.mpr ⟨vh,fun vb => off ?_⟩
    exact Finset.mem_filter.mpr ⟨uh,Reach.step (Finset.mem_filter.mp vb).2 ((G.symm _ _).trans uv)⟩
  have bl := Left.six ⟨x,xb⟩
  have cl := Right.six ⟨y,yc⟩
  have eq : C.card + B.card = H.card := Finset.card_sdiff_add_card_eq_card bs
  have b6 : B.card = 6 := by omega
  have c6 : C.card = 6 := by omega
  have bound (w) (wh : w ∈ H) : G.trianglesAt w ≤ 10 := by
    by_cases wb : w ∈ B
    · exact Left.smallRank b6 w wb
    · exact Right.smallRank c6 w (Finset.mem_sdiff.mpr ⟨wh,wb⟩)
  have cap : H.image G.trianglesAt ⊆ Finset.range 11 := by
    intro j hj
    obtain ⟨w,wh,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bound w wh))
  have count := Finset.card_le_card cap
  rw [Finset.card_image_of_injOn A.inj,Finset.card_range,twelve] at count
  omega

theorem Rigid.restrictTo (A : Rigid G H) : Rigid (restrict G H) H where
  sup := fun v vh => carrySupport G H v (A.sup v vh)
  inj := by
    intro x hx y hy same
    rw [rank G H A.sup x,rank G H A.sup y] at same
    exact A.inj hx hy same
  pos := by
    intro x hx
    rw [rank G H A.sup]
    exact A.pos x hx

private theorem pathJoin {a b c : Fin n} (ab : Reach G a b) (bc : Reach G b c) :
    Reach G a c := by
  induction bc with
  | refl => exact ab
  | step _ e ih => exact Reach.step ih e

theorem Rigid.connected (A : Rigid G H) (twelve : H.card = 12) (con : Connected G) :
    Connected (restrict G H) := by
  have replace (u v) (e : G.adj u v = true) : Reach (restrict G H) u v := by
    by_cases uh : u ∈ H
    · by_cases vh : v ∈ H
      · exact A.restrictTo.reachable twelve u uh v vh
      · exact Reach.step (Reach.refl _) ((external G H vh u).trans e)
    · exact Reach.step (Reach.refl _) ((congrFun (lowRow G H uh) v).trans e)
  intro u v
  have originalPath := con u v
  clear con
  induction originalPath with
  | refl => exact Reach.refl _
  | step _ e ih => exact pathJoin ih (replace _ _ e)

theorem rigidOfZero (G : Graph n) (H : Finset (Fin n)) (twelve : H.card = 12)
    (q : 13 ≤ triangleValueCount G) (low : ∀ v, v ∉ H → G.trianglesAt v = 0) :
    Rigid G H := by
  obtain ⟨inj,pos⟩ := H12ZeroStructure.positiveRanks G H (by omega) low
  exact ⟨fun v _ => H12ZeroStructure.supported G H low v,inj,pos⟩

#print axioms Formal384b.H12Trim.Rigid.reachable
#print axioms Formal384b.H12Trim.Rigid.connected
#print axioms Formal384b.H12Trim.rigidOfZero
end Formal384b.H12Trim
