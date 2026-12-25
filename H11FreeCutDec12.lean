module

public import H11NativeLonePairDec12
public import Formal384b.MaxCut

@[expose] public section

/-! A focus can be omitted on both sides of a pinned cut. The only
possible trouble among unpinned vertices is an unpaid internal cubic
adjacent to the focus. A residual degree-two vertex already seeing the
hub is handled by its one neutral neighbor plus cut balance. -/
namespace Formal384b.H11SinglePendant
open H11Rank

variable {n : Nat} {G : Graph n} {F : Physical G}

theorem enlargeGuards (G : Graph n) (s x : Fin n) (K L : Finset (Fin n))
    (sub : K ⊆ L) (ok : Guards G s K x) : Guards G s L x := by
  obtain ⟨a,b,ab,xa,xb,ha,hb⟩ := ok
  exact ⟨a,b,ab,xa,xb,ha.imp_right (fun h => sub h),hb.imp_right (fun h => sub h)⟩

structure PinSplit (F : Physical G) (f : Fin n) where
  L : Finset (Fin n)
  R : Finset (Fin n)
  leftIn : L ⊆ F.U.erase f
  rightIn : R ⊆ F.U.erase f
  apart : Disjoint L R
  left : ∀ x ∈ L, Guards G F.s R x
  right : ∀ x ∈ R, Guards G F.s L x
  focusL : Guards G F.s L f
  focusR : Guards G F.s R f
  weak : ∀ x ∈ F.U, x ≠ f → G.adj x f = true → G.adj x F.s ≠ true →
    degreeOn G (insert F.s F.U) x = 3 → x ∈ L ∨ x ∈ R

namespace PinSplit
variable {f : Fin n} (P : PinSplit F f)

def pins (x : Fin n) : Option Bool :=
  if x ∈ P.L then some false else if x ∈ P.R then some true else none

theorem pinLeft (c : VertexSet n) (hc : RespectsPins P.pins c) (x : Fin n) (hx : x ∈ P.L) :
    c x = false := hc x false (by simp [pins,hx])

theorem pinRight (c : VertexSet n) (hc : RespectsPins P.pins c) (x : Fin n) (hx : x ∈ P.R) :
    c x = true := by
  have xl : x ∉ P.L := fun h => Finset.disjoint_left.mp P.apart h hx
  exact hc x true (by simp [pins,hx,xl])

theorem residualFloor (P : PinSplit F f) (A : Frame F)
    (x : Fin n) (hx : x ∈ F.U.erase f) (xl : x ∉ P.L) (xr : x ∉ P.R) :
    3 ≤ degreeOn G (insert F.s (F.U.erase f)) x ∨
      (2 ≤ degreeOn G (insert F.s (F.U.erase f)) x ∧ G.adj x F.s = true) := by
  obtain ⟨xf,xu⟩ := Finset.mem_erase.mp hx
  have high := internalFloor A x xu
  have inside (y : Fin n) (hy : y ∈ insert F.s F.U) :
      y = f ∨ y ∈ insert F.s (F.U.erase f) := by
    rcases Finset.mem_insert.mp hy with eq | yu
    · exact Or.inr (Finset.mem_insert.mpr (Or.inl eq))
    by_cases yf : y = f
    · exact Or.inl yf
    · exact Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨yf,yu⟩)))
  have cap := singleDegree G (insert F.s F.U) (insert F.s (F.U.erase f)) x
    ⟨f,fun y hy _ => inside y hy⟩
  by_cases paid : G.adj x F.s = true
  · exact Or.inr ⟨by omega,paid⟩
  left
  by_cases edge : G.adj x f = true
  · have notThree : degreeOn G (insert F.s F.U) x ≠ 3 :=
      fun eq => (P.weak x xu xf edge paid eq).elim xl xr
    omega
  · have sub : ((insert F.s F.U).filter (fun y => G.adj x y = true)) ⊆
        (insert F.s (F.U.erase f)).filter (fun y => G.adj x y = true) := by
      intro y hy
      obtain ⟨yh,e⟩ := Finset.mem_filter.mp hy
      rcases inside y yh with eq | mem
      · exact False.elim (edge (eq ▸ e))
      · exact Finset.mem_filter.mpr ⟨mem,e⟩
    exact high.trans (Finset.card_le_card sub)

theorem freeGuardCount (P : PinSplit F f) (A : Frame F)
    (c : VertexSet n) (hc : RespectsPins P.pins c)
    (maximal : ∀ b, RespectsPins P.pins b →
      (induced G (insert F.s (F.U.erase f))).cutScore (mark (F.U.erase f)) b ≤
      (induced G (insert F.s (F.U.erase f))).cutScore (mark (F.U.erase f)) c)
    (x : Fin n) (hx : x ∈ F.U.erase f) (xl : x ∉ P.L) (xr : x ∉ P.R) :
    2 ≤ cardinal ((induced G (insert F.s (F.U.erase f))).cutGuard (mark (F.U.erase f)) c x) := by
  let W := F.U.erase f
  let H := insert F.s W
  let J := induced G H
  have active : mark W x = true := by simp [mark,W,hx]
  have xh : x ∈ H := Finset.mem_insert.mpr (Or.inr hx)
  have free : P.pins x = none := by simp [pins,xl,xr]
  have flip := graph_cut_balance_at_free J (mark W) c P.pins hc maximal x free
  have degree := graph_cut_degree_eq J (mark W) c x active
  have guards := graph_cut_guard_eq J (mark W) c x active
  have dj : J.degree x = degreeOn G H x := induced_degree G H x xh
  change 2 ≤ cardinal (J.cutGuard (mark W) c x)
  have floorX : 3 ≤ degreeOn G H x ∨ (2 ≤ degreeOn G H x ∧ G.adj x F.s = true) :=
    P.residualFloor A x hx xl xr
  rcases floorX with three | ⟨two,paid⟩
  · omega
  · have so : F.s ∉ W := fun h => F.hubOut (Finset.mem_erase.mp h).2
    have sh : F.s ∈ H := Finset.mem_insert_self _ _
    have neutral : J.cutNeutral (mark W) x F.s = true := by
      simp [J,Graph.cutNeutral,induced,mark,so,sh,xh,paid]
    have present : F.s ∈ (List.finRange n).filter (J.cutNeutral (mark W) x) := by simp [neutral]
    have pos : 0 < cardinal (J.cutNeutral (mark W) x) := List.length_pos_of_mem present
    omega

end PinSplit

theorem smallSide (W : Finset (Fin n)) (nine : W.card = 9) (c : VertexSet n) :
    ∃ b : Bool, (W.filter (fun x => c x = b)).card ≤ 4 := by
  have eq := Finset.card_filter_add_card_filter_not (s := W) (fun x => c x = true)
  have alt : W.filter (fun x => ¬ c x = true) = W.filter (fun x => c x = false) := by
    ext x
    cases h : c x <;> simp [h]
  rw [alt] at eq
  by_cases small : (W.filter (fun x => c x = true)).card ≤ 4
  · exact ⟨true,small⟩
  · exact ⟨false,by omega⟩

theorem transferCutGuard (G : Graph n) (W K : Finset (Fin n)) (s : Fin n)
    (c : VertexSet n) (b : Bool) (keep : W.filter (fun t => c t = b) ⊆ K)
    (x : Fin n) (diff : c x ≠ b) (y : Fin n)
    (guard : (induced G (insert s W)).cutGuard (mark W) c x y = true) :
    G.adj x y = true ∧ (y = s ∨ y ∈ K) := by
  have he := (Bool.and_eq_true_iff.mp guard).1
  have hc := (Bool.and_eq_true_iff.mp guard).2
  change (if x ∈ insert s W ∧ y ∈ insert s W then G.adj x y else false) = true at he
  split at he
  · rename_i side
    refine ⟨he,?_⟩
    rcases Finset.mem_insert.mp side.2 with eq | yw
    · exact Or.inl eq
    have cy : c y ≠ c x := by
      intro same
      simp [colorClass,mark,yw,same] at hc
    have yb : c y = b := by
      cases ex : c x <;> cases ey : c y <;> cases b <;> simp_all
    exact Or.inr (keep (Finset.mem_filter.mpr ⟨yw,yb⟩))
  · contradiction

theorem originalOfPinSplit (A : Frame F) (f : Fin n) (fu : f ∈ F.U) (P : PinSplit F f) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  let W := F.U.erase f
  let J := induced G (insert F.s W)
  let seed := fun x => (P.pins x).getD false
  have start : RespectsPins P.pins seed := by
    intro x b h
    simp [seed,h]
  obtain ⟨c,hc,maximal⟩ := exists_max_two_colors (RespectsPins P.pins)
    (J.cutScore (mark W)) seed start
  have nine : W.card = 9 := by
    unfold W
    rw [Finset.card_erase_of_mem fu,F.ten]
  obtain ⟨b,small⟩ := smallSide W nine c
  obtain ⟨K,keep,kw,four⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset (fun t => c t = b) W) small (by omega)
  have sub : K ⊆ F.U := fun _ h => (Finset.mem_erase.mp (kw h)).2
  have left (hb : b = false) : P.L ⊆ K := fun x h =>
    keep (Finset.mem_filter.mpr ⟨P.leftIn h,(P.pinLeft c hc x h).trans hb.symm⟩)
  have right (hb : b = true) : P.R ⊆ K := fun x h =>
    keep (Finset.mem_filter.mpr ⟨P.rightIn h,(P.pinRight c hc x h).trans hb.symm⟩)
  apply originalOfFourKeepers F K sub four
  intro x xu om
  by_cases xf : x = f
  · subst x
    cases hb : b with
    | false => exact enlargeGuards G _ _ _ _ (left hb) P.focusL
    | true => exact enlargeGuards G _ _ _ _ (right hb) P.focusR
  have xw : x ∈ W := Finset.mem_erase.mpr ⟨xf,xu⟩
  have diff : c x ≠ b := fun eq => om (keep (Finset.mem_filter.mpr ⟨xw,eq⟩))
  by_cases xl : x ∈ P.L
  · have val := P.pinLeft c hc x xl
    have hb : b = true := by
      cases eq : b with
      | true => rfl
      | false => exact False.elim (diff (val.trans eq.symm))
    exact enlargeGuards G _ _ _ _ (right hb) (P.left x xl)
  by_cases xr : x ∈ P.R
  · have val := P.pinRight c hc x xr
    have hb : b = false := by
      cases eq : b with
      | false => rfl
      | true => exact False.elim (diff (val.trans eq.symm))
    exact enlargeGuards G _ _ _ _ (left hb) (P.right x xr)
  have count := P.freeGuardCount A c hc maximal x xw xl xr
  obtain ⟨u,v,uv,gu,gv⟩ := two_vertices_of_cardinal _ count
  have uok := transferCutGuard G W K F.s c b keep x diff u gu
  have vok := transferCutGuard G W K F.s c b keep x diff v gv
  exact ⟨u,v,uv,uok.1,vok.1,uok.2,vok.2⟩

#print axioms PinSplit.residualFloor
#print axioms PinSplit.freeGuardCount
#print axioms originalOfPinSplit
end Formal384b.H11SinglePendant
