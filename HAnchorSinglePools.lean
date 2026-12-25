module

public import HAnchorSingleFrame

@[expose] public section

namespace Formal384b.Anchored.SingleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

theorem smallPool (G : Graph n) (N C : Nodes n) (k : Nat) (large : k ≤ N.card)
    (num : C.card ≤ k) (thin : ∀ x ∈ N, x ∉ C → degreeOn G N x ≤ 1) :
    edgeCount G N + k ≤ N.card + k*(k-1)/2 := by
  obtain ⟨F,keep,sub,size⟩ := Finset.exists_subsuperset_card_eq
    (show N ∩ C ⊆ N from Finset.inter_subset_left)
    ((Finset.card_le_card (show N ∩ C ⊆ C from Finset.inter_subset_right)).trans num) large
  have charge := charges G (show Disjoint F (N \ F) from Finset.disjoint_sdiff)
  rw [Finset.union_sdiff_of_subset sub] at charge
  have small := edgeBound G F
  rw [size] at small
  have pay (x) (hx : x ∈ N \ F) : degreeOn G N x ≤ 1 := by
    obtain ⟨xn,xf⟩ := Finset.mem_sdiff.mp hx
    exact thin x xn (fun xc => xf (keep (Finset.mem_inter.mpr ⟨xn,xc⟩)))
  have b := Finset.sum_le_sum pay
  rw [show (∑ _ ∈ N \ F, (1:Nat)) = (N \ F).card by simp,
    Finset.card_sdiff_of_subset sub,size] at b
  omega

include D

theorem impossible (k : Nat) (F J : Nodes n)
    (positive : 0 < k) (count : F.card + J.card + k ≤ 2*m+1)
    (left : ∀ x ∈ A, x ∉ F → G.trianglesAt x ≤ k)
    (right : ∀ x ∈ B, x ∉ J → G.trianglesAt x ≤ k) : False := by
  let V := (A \ F) ∪ (B \ J)
  have sub : V ⊆ actualHigh G := Finset.union_subset
    (Finset.Subset.trans Finset.sdiff_subset D.toSolo.aHigh)
    (Finset.Subset.trans Finset.sdiff_subset D.toSolo.bHigh)
  have big : k ≤ V.card := by
    change k ≤ ((A \ F) ∪ (B \ J)).card
    rw [Finset.card_union_of_disjoint (D.cut.apart.mono Finset.sdiff_subset Finset.sdiff_subset)]
    have a0 := Finset.card_sdiff_add_card_inter A F
    have b0 := Finset.card_sdiff_add_card_inter B J
    have a1 : (A ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
    have b1 : (B ∩ J).card ≤ J.card := Finset.card_le_card Finset.inter_subset_right
    rw [D.toSolo.aSize] at a0
    rw [D.toSolo.bSize] at b0
    omega
  have bound (x) (hx : x ∈ V) : G.trianglesAt x ≤ k := by
    rcases Finset.mem_union.mp hx with a|b
    · exact left x (Finset.mem_sdiff.mp a).1 (Finset.mem_sdiff.mp a).2
    exact right x (Finset.mem_sdiff.mp b).1 (Finset.mem_sdiff.mp b).2
  have lower : 2 ≤ k := by
    by_contra no
    have pos : 0 < V.card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    exact no ((D.C.floor x (sub hx)).trans (bound x hx))
  have few := D.toSolo.cap V (k-1) sub (fun x hx => by have h := bound x hx; omega)
  omega

theorem yThin {z} (h : z ∈ D.Y) : Thin G D.P z := by
  obtain ⟨near,out⟩ := Finset.mem_sdiff.mp h
  obtain ⟨zb,zc⟩ := Finset.mem_sdiff.mp near
  have miss : G.adj a z ≠ true := fun e => zc ((D.centers z).mpr ⟨zb,e⟩)
  have thin := D.toSolo.thinB z zb out (by
    intro x hx
    rw [D.frag,Finset.mem_singleton] at hx
    subst x
    exact miss)
  apply thin.restrict
  intro v va zv
  have vz := (G.symm _ _).trans zv
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun eq => miss (eq ▸ vz),va⟩,
    fun vl => out (D.light vl zb vz)⟩

theorem aThin {x} (xa : x ∈ A) (out : x ∉ ({p,q} : Nodes n)) (clear : x ∉ D.E) :
    Thin G (B \ D.T) x := by
  have no (y) (yt : y ∈ D.T) (yx : G.adj y x = true) : False :=
    clear (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xa,out⟩,y,yt,yx⟩)
  have thin := D.toSolo.thinA x xa out
    (fun y yb two => no _ (Finset.mem_filter.mpr ⟨yb,two⟩))
  exact thin.restrict (fun y yb xy => Finset.mem_sdiff.mpr
    ⟨yb,fun yt => no y yt ((G.symm _ _).trans xy)⟩)

theorem pSize : D.P.card = m - D.L.card := by
  have sub : D.L ⊆ A.erase a := by
    intro x xl
    have pin := (Finset.mem_filter.mp xl).1
    exact Finset.mem_erase.mpr ⟨fun e => D.afree (e ▸ pin),D.la xl⟩
  unfold P
  rw [Finset.card_sdiff_of_subset sub,Finset.card_erase_of_mem D.aa,D.toSolo.aSize]
  omega

def exceptions : Nodes n := (({p,q} : Nodes n) \ D.L) ∪ D.E

theorem exCard : D.exceptions.card ≤ 2-D.L.card+D.E.card := by
  have sub : D.L ⊆ ({p,q} : Nodes n) := Finset.filter_subset _ _
  have h := Finset.card_union_le (({p,q} : Nodes n) \ D.L) D.E
  rw [Finset.card_sdiff_of_subset sub,show ({p,q} : Nodes n).card = 2 by simp [D.ne]] at h
  exact h

theorem pLeaf (x) (xp : x ∈ D.P) (out : x ∉ D.exceptions) : Thin G B x := by
  have xr : x ∉ ({p,q} : Nodes n) :=
    fun h => out (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,(Finset.mem_sdiff.mp xp).2⟩))
  have xe : x ∉ D.E := fun h => out (Finset.mem_union_right _ h)
  exact D.toSolo.thinA x (D.pa' xp) xr (fun y yb two edge =>
    xe (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨D.pa' xp,xr⟩,y,
      Finset.mem_filter.mpr ⟨yb,two⟩,edge⟩))

#print axioms smallPool
#print axioms impossible
#print axioms yThin

end Frame
end Formal384b.Anchored.SingleA
