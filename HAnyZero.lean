module

public import H12TrimProjection

@[expose] public section

namespace Formal384b.HubPath
open H11Rank (degreeOn edgeCount nbr Supported splitHubRank induced)
open H12RealRank (relabel rankTransfer)
open H12Trim (Rigid projectDegree enumerated)
open H12Two (edgeNe)
variable {n : Nat} {G : Graph n} {K : Finset (Fin n)}

/-- The two endpoint counts share the contribution of triangles
    containing ab. The larger endpoint therefore has a triangle that
    omits the other endpoint. No finiteness bound on the order. -/
theorem offTriangle (G : Graph n) (a b : Fin n) (ab : G.adj a b = true)
    (gt : G.trianglesAt b < G.trianglesAt a) :
    ∃ x y, G.adj a x = true ∧ G.adj a y = true ∧ G.adj x y = true ∧ x ≠ b ∧ y ≠ b := by
  let U := (Finset.univ : Finset (Fin n)).erase b
  let V := (Finset.univ : Finset (Fin n)).erase a
  have ne := edgeNe G ab
  have au : a ∈ U := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have bv : b ∈ V := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have sup (x y : Fin n) : Supported G (insert x (Finset.univ.erase x)) y := by
    rw [Finset.insert_erase (Finset.mem_univ _)]
    exact fun _ _ _ _ _ => Finset.mem_univ _
  have left := splitHubRank G U b a (Finset.notMem_erase _ _) au (sup b a)
  have right := splitHubRank G V a b (Finset.notMem_erase _ _) bv (sup a b)
  have meet : degreeOn G (nbr G U a) b = degreeOn G (nbr G V b) a := by
    have ext : nbr G (nbr G U a) b = nbr G (nbr G V b) a := by
      ext i
      by_cases ia : i = a
      · subst i; simp [nbr,U,V,G.loopless]
      by_cases ib : i = b
      · subst i; simp [nbr,U,V,G.loopless]
      simp [nbr,U,V,ia,ib,and_comm]
    exact congrArg Finset.card ext
  rw [if_pos ab,meet] at left
  rw [if_pos ((G.symm _ _).trans ab)] at right
  by_contra none
  have z : edgeCount G (nbr G U a) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨xu,ax⟩ := Finset.mem_filter.mp hx
    obtain ⟨yu,ay⟩ := Finset.mem_filter.mp hy
    exact if_neg (fun h => none ⟨x,y,ax,ay,h.2,(Finset.mem_erase.mp xu).1,
      (Finset.mem_erase.mp yu).1⟩)
  omega

def Guards (G : Graph n) (K D : Finset (Fin n)) : Prop :=
  ∀ u ∈ K, u ∉ D → 2 ≤ degreeOn G D u

def Pass (G : Graph n) (H : Finset (Fin n)) (s : Fin n) : Prop :=
  ∃ D ⊆ H.erase s, 2 * D.card ≤ (H.erase s).card ∧ (∃ t ∈ D, G.adj s t = true) ∧
    Guards G (H.erase s) D

/-- Transport an actual minimum-degree induced graph to its own
    vertex type, take the smaller side there, and transport it back.
    No outside vertex can contribute an extra cut neighbor. -/
theorem inside (G : Graph n) (K : Finset (Fin n)) (a b : Fin n)
    (ak : a ∈ K) (bk : b ∈ K) (ab : G.adj a b = true)
    (gt : (induced G K).trianglesAt b < (induced G K).trianglesAt a)
    (mn : ∀ x ∈ K, 3 ≤ degreeOn G K x) :
    ∃ D ⊆ K, 2 * D.card ≤ K.card ∧ (a ∈ D ∨ b ∈ D) ∧ Guards G K D := by
  obtain ⟨r,all⟩ := enumerated K rfl
  obtain ⟨i,rfl⟩ := (all a).mp ak
  obtain ⟨j,rfl⟩ := (all b).mp bk
  let F := relabel G r
  have ij : F.adj i j = true := ab
  have higher : F.trianglesAt j < F.trianglesAt i := by
    rw [rankTransfer G K r all j,rankTransfer G K r all i]
    exact gt
  have floor (w) : 3 ≤ F.degree w := by
    rw [projectDegree G K r all w]
    exact mn _ ((all _).mpr ⟨w,rfl⟩)
  obtain ⟨x,y,ix,iy,xy,xj,yj⟩ := offTriangle F i j ij higher
  obtain ⟨B,half,hit,paid⟩ := EdgeSplit.coverTriangleEdge F i j x y floor ij ix iy xy xj yj
  have put (u) (hu : u ∈ B) : r u ∈ B.map r := Finset.mem_map.mpr ⟨u,hu,rfl⟩
  refine ⟨B.map r,?_,by rw [Finset.card_map]; exact half,hit.imp (put _) (put _),?_⟩
  · intro w hw
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hw
    exact (all _).mpr ⟨u,rfl⟩
  intro w wk off
  obtain ⟨l,rfl⟩ := (all w).mp wk
  obtain ⟨c,hc,d,hd,ne,lc,ld⟩ := paid l (fun h => off (put _ h))
  exact Finset.one_lt_card.mpr ⟨r c,Finset.mem_filter.mpr ⟨put _ hc,lc⟩,
    r d,Finset.mem_filter.mpr ⟨put _ hd,ld⟩,fun h => ne (r.injective h)⟩

/-- The residual minimum degree is the only local numerical
    hypothesis besides rank rigidity. -/
theorem zeroPass (G : Graph n) (H : Finset (Fin n)) (s : Fin n) (hs : s ∈ H)
    (A : Rigid G H) (mn : ∀ x ∈ H.erase s, 3 ≤ degreeOn G (H.erase s) x) :
    Pass G H s := by
  have inj : Set.InjOn G.trianglesAt (↑(H12Hub.link G H s) : Set (Fin n)) := by
    intro a ha b hb e
    exact A.inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 e
  obtain ⟨a,ha,b,hb,sa,sb,ab,gt⟩ := H12Hub.anchors G H s hs (A.pos s hs) inj
    (A.sup _ hs) (fun x hx => A.sup x (Finset.mem_filter.mp hx).1)
  obtain ⟨D,sub,size,hit,guards⟩ := inside G _ a b ha hb ab gt mn
  refine ⟨D,sub,size,?_,guards⟩
  rcases hit with h|h
  · exact ⟨a,h,sa⟩
  exact ⟨b,h,sb⟩

#print axioms Formal384b.HubPath.offTriangle
#print axioms Formal384b.HubPath.inside
#print axioms Formal384b.HubPath.zeroPass
end Formal384b.HubPath
