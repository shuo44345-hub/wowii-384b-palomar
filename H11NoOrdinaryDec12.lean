module

public import H11RootChoiceDec12

@[expose] public section

namespace Formal384b.H11Reserve
open H11Rank H11SinglePendant
variable {n : Nat}

/-- All actual degree-two vertices cannot simultaneously have zero
triangle count when the upper bound q ≤ h+2 is sharp. -/
theorem lowTriangle (G : Graph n) (sat : G.highCount + 2 ≤ triangleValueCount G) :
    ∃ a x b, G.degree a = 2 ∧ G.adj x a = true ∧ G.adj x b = true ∧ G.adj a b = true := by
  have nonzero : ∃ a, a ∉ actualHigh G ∧ G.trianglesAt a ≠ 0 := by
    by_contra fail
    let R := (actualHigh G).image G.trianglesAt
    let L := (List.finRange n).map G.trianglesAt
    have cover : (distinctValues L).toFinset ⊆ insert 0 R := by
      intro t ht
      have seen := (mem_distinctValues t L).mp (List.mem_toFinset.mp ht)
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp seen
      by_cases ah : a ∈ actualHigh G
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨a,ah,rfl⟩))
      · have zero : G.trianglesAt a = 0 := by
          by_contra nz
          exact fail ⟨a,ah,nz⟩
        exact Finset.mem_insert.mpr (Or.inl zero)
    have cmp := Finset.card_le_card cover
    rw [List.toFinset_card_of_nodup (distinctValues_nodup L)] at cmp
    change triangleValueCount G ≤ _ at cmp
    have z := Finset.card_insert_le 0 R
    have cap : R.card ≤ (actualHigh G).card := Finset.card_image_le
    have size := actualHighCard G
    omega
  obtain ⟨a,low,nz⟩ := nonzero
  let L := (List.finRange n).flatMap fun x =>
    (List.finRange n).filter fun y =>
      decide (x.val < y.val) && G.adj a x && G.adj a y && G.adj x y
  change L.length ≠ 0 at nz
  have member : ∃ b, b ∈ L := by
    cases e : L with
    | nil => rw [e] at nz; exact False.elim (nz rfl)
    | cons b bs => exact ⟨b,by simp⟩
  obtain ⟨b,hb⟩ := member
  obtain ⟨x,_,filt⟩ := List.mem_flatMap.mp hb
  have edges := (List.mem_filter.mp filt).2
  simp only [Bool.and_eq_true] at edges
  obtain ⟨⟨⟨_,ax⟩,ab⟩,xb⟩ := edges
  have xa := (G.symm _ _).trans ax
  have lower := triangleDegree G x a b xa xb ab
  rw [memHigh] at low
  exact ⟨a,x,b,by omega,xa,xb,ab⟩

/-- If no high vertex sees a low triangle, omit one vertex of an
isolated triangle, together with at least six high vertices. -/
theorem noRoots (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (zero : (roots G).card = 0) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7 ∧ gammaTwo G ≤ n-7 := by
  obtain ⟨a,x,b,d,xa,xb,ab⟩ := lowTriangle G (by omega)
  have out (v w : Fin n) (va : G.adj v a = true) (vw : G.adj v w = true)
      (aw : G.adj a w = true) : v ∉ ({a} : Finset (Fin n)) ∪ (actualHigh G \ roots G) := by
    intro mem
    rcases Finset.mem_union.mp mem with eq | inW
    · exact edgeNe G va (Finset.mem_singleton.mp eq)
    · have hi := (memHigh G v).mp (Finset.mem_sdiff.mp inW).1
      exact (Finset.mem_sdiff.mp inW).2 ((inRoots G v).mpr ⟨hi,a,w,d,va,vw,aw⟩)
  have apart : Disjoint ({a} : Finset (Fin n)) (actualHigh G) := by
    simp [memHigh,d]
  refine actualReserve G q h (roots G) {a} (rootIn G) apart (supportAway G) ?_ (by simp [zero])
  intro t ht
  have ta := Finset.mem_singleton.mp ht
  subst t
  exact ⟨x,b,edgeNe G xb,(G.symm _ _).trans xa,ab,out x b xa xb ab,
    out b x ((G.symm _ _).trans ab) ((G.symm _ _).trans xb) ((G.symm _ _).trans xa)⟩

theorem originalNoOrdinary (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (none : NoOrdinary G) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7 ∧ gammaTwo G ≤ n-7 := by
  by_cases many : 2 ≤ (roots G).card
  · exact severalRoots G q h none many
  by_cases zero : (roots G).card = 0
  · exact noRoots G q h zero
  obtain ⟨s,eq⟩ := Finset.card_eq_one.mp (show (roots G).card = 1 by omega)
  obtain ⟨a,b,P⟩ := rootPair none s (by rw [eq]; simp)
  have only (x y z : Fin n) (hi : 3 ≤ G.degree x) (d : G.degree y = 2)
      (xy : G.adj x y = true) (xz : G.adj x z = true) (yz : G.adj y z = true) : x = s := by
    have mem := (inRoots G x).mpr ⟨hi,y,z,d,xy,xz,yz⟩
    rw [eq] at mem
    exact Finset.mem_singleton.mp mem
  obtain ⟨⟨T,ok,sz⟩,gm⟩ := nativeLowChain G q h s a b P.high P.lo P.low
    ((G.symm _ _).trans P.xa) P.ab only
  rw [q] at gm
  exact ⟨T,ok,sz,gm⟩

/-- Original graph, arbitrary n, no connectivity or normalization
assumptions. The only excluded case is an ordinary ear. -/
theorem nativeNoOrdinary (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (none : ∀ x a b, 3 ≤ G.degree x → G.degree a = 2 →
      G.adj x a = true → G.adj x b = true → G.adj a b = true → G.degree b ≤ 2) :
    (∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7) ∧
      gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  obtain ⟨T,ok,sz,gm⟩ := originalNoOrdinary G q h none
  exact ⟨⟨T,ok,sz⟩,by rw [q]; exact gm⟩

#print axioms lowTriangle
#print axioms originalNoOrdinary
#print axioms nativeNoOrdinary
end Formal384b.H11Reserve
