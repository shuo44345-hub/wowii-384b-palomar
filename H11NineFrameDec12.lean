module

public import H11ChooseTipDec12
public import Q13NineFreeWideDec12

@[expose] public section

namespace Formal384b.H11Carry.Choice
open H11SinglePendant H11Rank H11Reserve Q13Nine
variable {n : Nat} {G : Graph n} (C : Choice G)

abbrev H (_ : Choice G) := actualHigh G
abbrev F := (C.H.erase C.a).erase C.b
def U := C.F.filter (fun x => ∀ y, G.adj x y = true → y ∈ C.F)
def A := C.F.filter (fun x => G.adj x C.a = true ∧ G.adj x C.b = true)

theorem ha : C.a ∈ C.H := (memHigh G _).mpr C.ear.2.1
theorem hb : C.b ∈ C.H := (memHigh G _).mpr C.ear.2.2.1
theorem ab : C.a ≠ C.b := edgeNe G C.ear.2.2.2.2.2
theorem af : C.a ∉ C.F := by simp
theorem bf : C.b ∉ C.F := by simp
theorem tf : C.t ∉ C.F := by
  intro h
  have hi := (memHigh G _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
  have lo := C.ear.1
  omega

theorem sub : C.F ⊆ C.H := fun _ h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
theorem size : C.H.card = 11 := (actualHighCard G).trans C.h
theorem be : C.b ∈ C.H.erase C.a := Finset.mem_erase.mpr ⟨C.ab.symm,C.hb⟩
theorem nine : C.F.card = 9 := by
  rw [Finset.card_erase_of_mem C.be,Finset.card_erase_of_mem C.ha,C.size]
theorem split : insert C.a (insert C.b C.F) = C.H := by
  rw [Finset.insert_erase C.be,Finset.insert_erase C.ha]
theorem sat : Set.InjOn G.trianglesAt (↑C.H : Set (Fin n)) ∧
    ∀ x ∈ C.H, 2 ≤ G.trianglesAt x := by
  apply separation G C.H (by rw [C.size,C.q])
  intro v hv
  change v ∉ actualHigh G at hv
  rw [memHigh] at hv
  omega

theorem uf : C.U ⊆ C.F := Finset.filter_subset _ _
theorem restricted {x : Fin n} (xu : x ∈ C.U) {y : Fin n} (xy : G.adj x y = true) :
    y ∈ C.F := (Finset.mem_filter.mp xu).2 y xy
theorem active : C.A ⊆ C.F \ C.U := by
  intro x hx
  obtain ⟨xf,xa,_⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_sdiff.mpr ⟨xf,fun xu => C.af (C.restricted xu xa)⟩
theorem exactRank (x : Fin n) (xu : x ∈ C.U) :
    G.trianglesAt x = freeRank G C.F x :=
  actualLinkEdges G C.F x (C.uf xu) (fun _ _ xy _ _ => C.restricted xu xy)
theorem arm (x y : Fin n) (out : y ∉ C.F) :
    degreeOn G (nbr G C.F x) y ≤ degreeOn G (C.F \ C.U) x := by
  unfold degreeOn
  apply Finset.card_le_card
  intro v hv
  obtain ⟨vn,yv⟩ := Finset.mem_filter.mp hv
  obtain ⟨vf,xv⟩ := Finset.mem_filter.mp vn
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
    ⟨vf,fun vu => out (C.restricted vu ((G.symm _ _).trans yv))⟩,xv⟩

theorem upper (x : Fin n) (xf : x ∈ C.F) :
    G.trianglesAt x ≤ freeTop G C.F C.U C.A x := by
  unfold freeTop
  by_cases xu : x ∈ C.U
  · rw [if_pos xu,C.exactRank x xu]
    omega
  rw [if_neg xu]
  have raw := C.offCap x (C.sub xf) (fun e => C.af (e ▸ xf)) (fun e => C.bf (e ▸ xf))
  have eq : nbr G C.H x = nbr G (insert C.a (insert C.b C.F)) x := by rw [C.split]
  rw [eq] at raw
  have ao : C.a ∉ nbr G C.F x := fun h => C.af (Finset.mem_filter.mp h).1
  have bo : C.b ∉ nbr G C.F x := fun h => C.bf (Finset.mem_filter.mp h).1
  have aob : C.a ∉ insert C.b (nbr G C.F x) := by simp [C.ab,ao]
  have aa := C.arm x C.a C.af
  have bb := C.arm x C.b C.bf
  unfold freeRank
  unfold nbr at raw
  rw [Finset.filter_insert,Finset.filter_insert] at raw
  change G.trianglesAt x ≤ edgeCount G
    (if G.adj x C.a = true then insert C.a
      (if G.adj x C.b = true then insert C.b (nbr G C.F x) else nbr G C.F x)
    else if G.adj x C.b = true then insert C.b (nbr G C.F x) else nbr G C.F x) + 1 at raw
  by_cases xa : G.adj x C.a = true
  · rw [if_pos xa] at raw
    by_cases xb : G.adj x C.b = true
    · rw [if_pos xb,edgeInsert G _ C.a aob,edgeInsert G _ C.b bo] at raw
      have extra : degreeOn G (insert C.b (nbr G C.F x)) C.a ≤ degreeOn G (nbr G C.F x) C.a + 1 := by
        unfold degreeOn
        rw [Finset.filter_insert,if_pos C.ear.2.2.2.2.2]
        exact Finset.card_insert_le _ _
      have hit : x ∈ C.A := Finset.mem_filter.mpr ⟨xf,xa,xb⟩
      rw [if_pos hit]
      omega
    rw [if_neg xb,edgeInsert G _ C.a ao] at raw
    omega
  rw [if_neg xa] at raw
  by_cases xb : G.adj x C.b = true
  · rw [if_pos xb,edgeInsert G _ C.b bo] at raw
    omega
  rw [if_neg xb] at raw
  omega

#print axioms exactRank
#print axioms upper
end Formal384b.H11Carry.Choice
