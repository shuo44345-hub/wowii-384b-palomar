module

public import HAnchorRootsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11Strict
variable {n : Nat} {G : Graph n} {P Q : Nodes n} {t v x y : Fin n}

def options (G : Graph n) (t x : Fin n) := nbr G (actualHigh G) x \ contacts G t

theorem countOptions (G : Graph n) (dt : G.degree t = 2) (hx : x ∈ contacts G t) :
    degreeOn G (actualHigh G) x ≤ (options G t x).card + 1 := by
  have sub : nbr G (actualHigh G) x ⊆ options G t x ∪ (contacts G t).erase x := by
    intro z hz
    by_cases hit : z ∈ contacts G t
    · have xz := (Finset.mem_filter.mp hz).2
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨(edgeNe G xz).symm,hit⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hz,hit⟩))
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hx,pairSize G _ dt] at le
  exact le

theorem hasOption (C : Core G) (dt : G.degree t = 2) (hx : x ∈ contacts G t) :
    (options G t x).Nonempty := by
  have le := countOptions G dt hx
  have hi := highFloor C dt hx
  exact Finset.card_pos.mp (by omega)

theorem distinctOptions (C : Core G) (dt : G.degree t = 2) (dv : G.degree v = 2)
    (ne : t ≠ v) (hx : x ∈ contacts G t) (hy : y ∈ contacts G v) :
    ∃ r ∈ options G t x, ∃ s ∈ options G v y, r ≠ s := by
  by_contra fail
  obtain ⟨r,hr⟩ := hasOption C dt hx
  obtain ⟨s,hs⟩ := hasOption C dv hy
  have forced (i : Fin n) (hi : i ∈ options G t x) (j : Fin n) (hj : j ∈ options G v y) :
      i = j := by
    by_contra nij
    exact fail ⟨i,hi,j,hj,nij⟩
  have one : (options G t x).card ≤ 1 := Finset.card_le_one.mpr
    (fun i hi j hj => (forced i hi s hs).trans (forced j hj s hs).symm)
  have one' : (options G v y).card ≤ 1 := Finset.card_le_one.mpr
    (fun i hi j hj => (forced r hr i hi).symm.trans (forced r hr j hj))
  have cx := countOptions G dt hx
  have cy := countOptions G dv hy
  have rx := rankTwo C dt hx (by omega)
  have ry := rankTwo C dv hy (by omega)
  have eq := C.unique (rootsHigh C dt hx) (rootsHigh C dv hy) (rx.trans ry.symm)
  exact Finset.disjoint_left.mp (pairApart C dt dv ne) hx (eq.symm ▸ hy)

theorem paired (size : P.card = 2) (hx : x ∈ P) :
    ∃ u ∈ P, ∀ z ∈ P, z = x ∨ z = u := by
  have one : (P.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx,size]
  obtain ⟨u,h⟩ := Finset.card_eq_one.mp one
  have eq : P = {x,u} := by
    have e := Finset.insert_erase hx
    rw [h] at e
    exact e.symm
  rw [eq]
  exact ⟨u,by simp,fun z hz => by simpa using hz⟩

theorem crossed (C : Core G) (dt : G.degree t = 2) (dv : G.degree v = 2)
    (ne : t ≠ v) (hx : x ∈ contacts G t) (hy : y ∈ contacts G v) (edge : G.adj x y = true) :
    ∃ A B, Rule G (contacts G t) (contacts G v) A B := by
  obtain ⟨i,hi,li⟩ := paired (pairSize G t dt) hx
  obtain ⟨j,hj,lj⟩ := paired (pairSize G v dv) hy
  obtain ⟨r,hr,s,hs,rs⟩ := distinctOptions C dt dv ne hi hj
  obtain ⟨rh,ro⟩ := Finset.mem_sdiff.mp hr
  obtain ⟨sh,so⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨rH,ir⟩ := Finset.mem_filter.mp rh
  obtain ⟨sH,js⟩ := Finset.mem_filter.mp sh
  let A := insert s (contacts G t)
  let B := actualHigh G \ A
  have left : contacts G t ⊆ A := fun _ h => Finset.mem_insert.mpr (Or.inr h)
  have sub : A ⊆ actualHigh G := Finset.insert_subset sH (rootsHigh C dt)
  have right : contacts G v ⊆ B := by
    intro z hz
    apply Finset.mem_sdiff.mpr
    refine ⟨rootsHigh C dv hz,?_⟩
    intro h
    rcases Finset.mem_insert.mp h with e | e
    · exact so (e ▸ hz)
    · exact Finset.disjoint_left.mp (pairApart C dt dv ne) e hz
  have rb : r ∈ B := Finset.mem_sdiff.mpr ⟨rH,fun h => (Finset.mem_insert.mp h).elim rs ro⟩
  refine ⟨A,B,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub,left,right,?_,?_⟩
  · intro z hz
    rcases li z hz with e | e
    · subst z; exact ⟨y,right hy,edge⟩
    · subst z; exact ⟨r,rb,ir⟩
  · intro z hz
    rcases lj z hz with e | e
    · subst z; exact ⟨x,left hx,(G.symm _ _).trans edge⟩
    · subst z; exact ⟨s,Finset.mem_insert_self _ _,js⟩

theorem together (C : Core G) (dt : G.degree t = 2) (dv : G.degree v = 2)
    (quiet : ¬ ∃ i ∈ contacts G t, ∃ j ∈ contacts G v, G.adj i j = true) :
    ∃ A B, Rule G (contacts G t ∪ contacts G v) ∅ A B := by
  let A := contacts G t ∪ contacts G v
  have sub : A ⊆ actualHigh G := Finset.union_subset (rootsHigh C dt) (rootsHigh C dv)
  refine ⟨A,actualHigh G \ A,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub,
    Finset.Subset.refl _,Finset.empty_subset _,?_,by simp⟩
  intro i h
  rcases Finset.mem_union.mp h with l | r
  · obtain ⟨j,hj⟩ := hasOption C dt l
    obtain ⟨h,off⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨jh,ij⟩ := Finset.mem_filter.mp h
    exact ⟨j,Finset.mem_sdiff.mpr ⟨jh,fun x => (Finset.mem_union.mp x).elim off
      (fun y => quiet ⟨i,l,j,y,ij⟩)⟩,ij⟩
  · obtain ⟨j,hj⟩ := hasOption C dv r
    obtain ⟨h,off⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨jh,ij⟩ := Finset.mem_filter.mp h
    exact ⟨j,Finset.mem_sdiff.mpr ⟨jh,fun x => (Finset.mem_union.mp x).elim
      (fun y => quiet ⟨j,y,i,r,(G.symm _ _).trans ij⟩) off⟩,ij⟩

#print axioms distinctOptions
#print axioms crossed
#print axioms together
end Formal384b.Anchored
