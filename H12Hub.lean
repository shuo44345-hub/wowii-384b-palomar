module

public import H12RealRankTransport
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Recover actual edge anchors from true triangle ranks. No degree
    assumption on the hub or upper bound on the number of its neighbors. -/
namespace Formal384b.H12Hub
open H11Rank (induced degreeOn Supported actualRank)
open H12RealRank (directed tri)
variable {n : Nat}

def link (G : Graph n) (H : Finset (Fin n)) (s : Fin n) : Finset (Fin n) :=
  H.filter (fun y => G.adj s y = true)

theorem inside (G : Graph n) (H : Finset (Fin n)) (s x : Fin n)
    (hx : x ∈ link G H s) : x ∈ H.erase s := by
  obtain ⟨xh,sx⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_erase.mpr ⟨?_,xh⟩
  intro e
  subst x
  rw [G.loopless] at sx
  contradiction

theorem eraseHub (G : Graph n) (H : Finset (Fin n)) (s x : Fin n)
    (hs : s ∈ H) (hx : x ∈ link G H s) (sup : Supported G H x) :
    G.trianglesAt x = (induced G (H.erase s)).trianglesAt x + degreeOn G (link G H s) x := by
  let L := link G H s
  let W := L.filter (fun y => G.adj x y = true)
  let inc := fun y => if y ∈ W then 1 else 0
  have hx' := inside G H s x hx
  obtain ⟨xh,sx⟩ := Finset.mem_filter.mp hx
  have xs := (G.symm x s).trans sx
  have point (y z : Fin n) :
      tri (induced G H) x y z =
      tri (induced G (H.erase s)) x y z +
      (if y = s then inc z else 0) + (if z = s then inc y else 0) := by
    by_cases hy : y = s
    · subst y
      by_cases hz : z = s
      · subst z; simp [tri,induced,inc,W,L,link,G.loopless]
      by_cases h : z ∈ H <;> simp [tri,induced,inc,W,L,link,xh,xs,hs,h,hz,and_comm]
    by_cases hz : z = s
    · subst z
      by_cases h : y ∈ H <;>
        simp [tri,induced,inc,W,L,link,xh,xs,hs,h,hy,G.symm y s,and_comm]
    have xne := (Finset.mem_erase.mp hx').1
    simp [tri,induced,hy,hz,xh,xne]
  have weight : (∑ y, inc y) = degreeOn G L x := by
    have eq : Finset.univ.filter (fun y => y ∈ W) = W := by ext y; simp
    change (∑ y, if y ∈ W then 1 else 0) = W.card
    rw [← Finset.card_filter,eq]
  have row : (∑ y : Fin n, ∑ z, if y = s then inc z else 0) = degreeOn G L x := by
    rw [Finset.sum_comm]
    simpa using weight
  have col : (∑ y, ∑ z : Fin n, if z = s then inc y else 0) = degreeOn G L x := by
    simpa using weight
  have dv := directed (induced G H) x
  simp only [point,Finset.sum_add_distrib] at dv
  rw [row,col,← directed,← actualRank G H x xh sup] at dv
  change _ = _ + degreeOn G L x
  omega

theorem linkEdge (G : Graph n) (H : Finset (Fin n)) (s : Fin n)
    (pos : 0 < G.trianglesAt s) (sup : Supported G H s) :
    ∃ a ∈ link G H s, ∃ b ∈ link G H s, G.adj a b = true := by
  by_contra none
  have z (x y : Fin n) : tri G s x y = 0 := by
    unfold tri
    apply if_neg
    rintro ⟨sx,sy,xy⟩
    have a := sup x y sx sy xy
    have b := sup y x sy sx ((G.symm y x).trans xy)
    exact none ⟨x,Finset.mem_filter.mpr ⟨a,sx⟩,y,Finset.mem_filter.mpr ⟨b,sy⟩,xy⟩
  have d := directed G s
  simp only [z,Finset.sum_const_zero] at d
  omega

/-- At a vertex of maximum link degree d, the vertex and all d of its
    neighbors have link degrees in [1,d]. Equal residual ranks throughout
    that star would force a repeated original rank. -/
theorem gap (G : Graph n) (B : Finset (Fin n)) (r : Fin n → Nat)
    (inj : Set.InjOn G.trianglesAt (↑B : Set (Fin n)))
    (eq : ∀ x ∈ B, G.trianglesAt x = r x + degreeOn G B x)
    (edge : ∃ a ∈ B, ∃ b ∈ B, G.adj a b = true) :
    ∃ a ∈ B, ∃ b ∈ B, G.adj a b = true ∧ r a ≠ r b := by
  obtain ⟨p,hp,q,hq,pq⟩ := edge
  obtain ⟨a,ha,md⟩ := Finset.exists_max_image B (degreeOn G B) ⟨p,hp⟩
  have pos : 0 < degreeOn G B a :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,pq⟩⟩) (md p hp)
  let F := B.filter (fun x => G.adj a x = true)
  let T := insert a F
  have sub : T ⊆ B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact ha
    · exact (Finset.mem_filter.mp h).1
  have count : T.card = degreeOn G B a + 1 := by
    have off : a ∉ F := by simp [F,G.loopless]
    exact Finset.card_insert_of_notMem off
  by_contra none
  have star (x) (hx : x ∈ T) :
      r x = r a ∧ 0 < degreeOn G B x := by
    rcases Finset.mem_insert.mp hx with h | h
    · subst x; exact ⟨rfl,pos⟩
    obtain ⟨xb,ax⟩ := Finset.mem_filter.mp h
    refine ⟨?_,Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,(G.symm x a).trans ax⟩⟩⟩
    by_contra ne
    exact none ⟨a,ha,x,xb,ax,Ne.symm ne⟩
  let code := fun x => degreeOn G B x - 1
  have mono : Set.InjOn code (↑T : Set (Fin n)) := by
    intro x hx y hy h
    obtain ⟨rx,dx⟩ := star x hx
    obtain ⟨ry,dy⟩ := star y hy
    apply inj (sub hx) (sub hy)
    rw [eq _ (sub hx),eq _ (sub hy),rx,ry]
    change degreeOn G B x - 1 = degreeOn G B y - 1 at h
    omega
  have cap : T.image code ⊆ Finset.range (degreeOn G B a) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    have h := md x (sub hx)
    exact Finset.mem_range.mpr (by unfold code; omega)
  have k := Finset.card_le_card cap
  rw [Finset.card_image_of_injOn mono,Finset.card_range,count] at k
  omega

theorem anchors (G : Graph n) (H : Finset (Fin n)) (s : Fin n)
    (hs : s ∈ H) (pos : 0 < G.trianglesAt s)
    (inj : Set.InjOn G.trianglesAt (↑(link G H s) : Set (Fin n)))
    (supS : Supported G H s) (sup : ∀ x ∈ link G H s, Supported G H x) :
    ∃ a ∈ H.erase s, ∃ b ∈ H.erase s, G.adj s a = true ∧ G.adj s b = true ∧
      G.adj a b = true ∧
      (induced G (H.erase s)).trianglesAt b < (induced G (H.erase s)).trianglesAt a := by
  obtain ⟨a,ha,b,hb,ab,ne⟩ := gap G (link G H s) (induced G (H.erase s)).trianglesAt
    inj (fun x hx => eraseHub G H s x hs hx (sup x hx)) (linkEdge G H s pos supS)
  have xa := inside G H s a ha
  have xb := inside G H s b hb
  have sa := (Finset.mem_filter.mp ha).2
  have sb := (Finset.mem_filter.mp hb).2
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨b,xb,a,xa,sb,sa,(G.symm b a).trans ab,lt⟩
  · exact ⟨a,xa,b,xb,sa,sb,ab,gt⟩

#print axioms Formal384b.H12Hub.eraseHub
#print axioms Formal384b.H12Hub.gap
#print axioms Formal384b.H12Hub.anchors
end Formal384b.H12Hub
