module

public import HAnchorThinDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

theorem edgeOfBit (G : Graph n) (x y : Fin n) (one : bit G x y = 1) :
    G.adj x y = true := by
  by_contra none
  rw [bitOff G x y none] at one
  omega

namespace Solo
variable (S : Solo m G t p q A B)
include S

/-- Pin y in B and trade it for a and x. Some remaining vertex z
must have fewer than two external guards in the new omission. -/
theorem exchangeLoss (a x y : Fin n) (aa : a ∈ A) (xa : x ∈ A) (yb : y ∈ B)
    (ap : a ∉ ({p,q} : Nodes n)) (xp : x ∉ ({p,q} : Nodes n))
    (ne : a ≠ x) (miss : G.adj a x ≠ true)
    (ha : 1 ≤ degreeOn G A a) (hx : 1 ≤ degreeOn G A x)
    (ya : G.adj y a = true) (yx : G.adj y x = true) :
    ∃ z ∈ B, z ≠ y ∧ degreeOn G A z + bit G z y < 2 + bit G z a + bit G z x := by
  let T := insert a (insert x (B.erase y))
  have ab := S.cut.toRule.out aa
  have xb := S.cut.toRule.out xa
  have yout : y ∉ T := by simp [T,edgeNe G ya,edgeNe G yx]
  have xo : x ∉ B.erase y := fun h => xb (Finset.mem_erase.mp h).2
  have ao : a ∉ insert x (B.erase y) := fun h =>
    (Finset.mem_insert.mp h).elim ne (fun k => ab (Finset.mem_erase.mp k).2)
  have mate (u : Fin n) (hu : 1 ≤ degreeOn G A u) (yu : G.adj y u = true)
      (ua : G.adj u a ≠ true) (ux : G.adj u x ≠ true) : 2 ≤ off G T u := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (nbr G A u).card from hu)
    obtain ⟨va,uv⟩ := Finset.mem_filter.mp hv
    have vy : v ≠ y := by intro e; subst v; exact S.cut.toRule.out va yb
    apply twoGuards vy uv ((G.symm _ _).trans yu) _ yout
    intro h
    rcases Finset.mem_insert.mp h with e | h
    · subst v; exact ua uv
    rcases Finset.mem_insert.mp h with e | h
    · subst v; exact ux uv
    exact S.cut.toRule.out va (Finset.mem_erase.mp h).2
  have sub : T ⊆ actualHigh G :=
    Finset.insert_subset (S.aHigh aa) (Finset.insert_subset (S.aHigh xa)
      ((Finset.erase_subset _ _).trans S.bHigh))
  have free (z : Fin n) (zt : z ∈ T) : z ∉ ({p,q} : Nodes n) := by
    rcases Finset.mem_insert.mp zt with e | h
    · subst z; exact ap
    rcases Finset.mem_insert.mp h with e | h
    · subst z; exact xp
    exact S.bOff (Finset.mem_erase.mp h).2
  by_contra no
  have le := S.smallFree T sub free (by
    intro z zt
    rcases Finset.mem_insert.mp zt with e | h
    · subst z; exact mate a ha ya (by simp [G.loopless]) miss
    rcases Finset.mem_insert.mp h with e | h
    · subst z; exact mate x hx yx (by rw [G.symm]; exact miss) (by simp [G.loopless])
    obtain ⟨zy,zb⟩ := Finset.mem_erase.mp h
    have left : 2 + bit G z a + bit G z x ≤ degreeOn G A z + bit G z y :=
      le_of_not_gt (fun less => no ⟨z,zb,zy,less⟩)
    have old := degreeOff G B z
    rw [S.offB zb] at old
    have new := degreeOff G T z
    change degreeOn G (insert a (insert x (B.erase y))) z + off G T z = _ at new
    rw [degreeAdd G _ a z ao,degreeAdd G _ x z xo] at new
    have rm := degreeAdd G (B.erase y) y z (Finset.notMem_erase _ _)
    rw [Finset.insert_erase yb] at rm
    omega)
  unfold T at le
  rw [Finset.card_insert_of_notMem ao,Finset.card_insert_of_notMem xo,
    Finset.card_erase_of_mem yb,S.bSize] at le
  omega

theorem exchangeRaw (a x y : Fin n) (aa : a ∈ A) (xa : x ∈ A) (yb : y ∈ B)
    (ap : a ∉ ({p,q} : Nodes n)) (xp : x ∉ ({p,q} : Nodes n))
    (ne : a ≠ x) (miss : G.adj a x ≠ true)
    (ha : 1 ≤ degreeOn G A a) (hx : 1 ≤ degreeOn G A x)
    (ya : G.adj y a = true) (yx : G.adj y x = true) :
    ∃ z ∈ B, z ≠ y ∧
      ((degreeOn G A z = 2 ∧ (G.adj z a = true ∨ G.adj z x = true) ∧
        (G.adj z y = true → G.adj z a = true ∧ G.adj z x = true)) ∨
       (degreeOn G A z = 3 ∧ G.adj z a = true ∧ G.adj z x = true ∧ G.adj z y ≠ true)) := by
  obtain ⟨z,zb,ne',loss⟩ := S.exchangeLoss a x y aa xa yb ap xp ne miss ha hx ya yx
  have safe := S.bSafe zb
  rw [S.offB zb] at safe
  have a1 := bitLe G z a
  have x1 := bitLe G z x
  refine ⟨z,zb,ne',?_⟩
  by_cases lo : degreeOn G A z = 2
  · left
    refine ⟨lo,?_,?_⟩
    · by_cases e : bit G z a = 1
      · exact Or.inl (edgeOfBit G _ _ e)
      · exact Or.inr (edgeOfBit G _ _ (by omega))
    · intro e
      rw [bitBy G z y e] at loss
      exact ⟨edgeOfBit G _ _ (by omega),edgeOfBit G _ _ (by omega)⟩
  · right
    refine ⟨by omega,edgeOfBit G _ _ (by omega),edgeOfBit G _ _ (by omega),?_⟩
    intro e
    rw [bitBy G z y e] at loss
    omega

theorem anchorMiss (a x z : Fin n) (ap : a ∉ ({p,q} : Nodes n))
    (xp : x ∉ ({p,q} : Nodes n)) (aa : a ∈ A) (xa : x ∈ A) (ne : a ≠ x)
    (anc : z ∈ anchors G {p,q} B) (low : degreeOn G A z = 2)
    (za : G.adj z a = true) : G.adj z x ≠ true := by
  intro zx
  obtain ⟨_,u,up,eq⟩ := (anchorIff _ _ _ _).mp anc
  have ua : u ≠ a := by intro e; subst u; exact ap up
  have ux : u ≠ x := by intro e; subst u; exact xp up
  have uz : G.adj u z = true :=
    (Finset.mem_filter.mp (show z ∈ nbr G B u by rw [eq]; simp)).2
  have sub : ({u,a,x} : Nodes n) ⊆ nbr G A z := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨S.cut.left up,(G.symm _ _).trans uz⟩
    · exact Finset.mem_filter.mpr ⟨aa,za⟩
    · exact Finset.mem_filter.mpr ⟨xa,zx⟩
  have le := Finset.card_le_card sub
  change (nbr G A z).card = 2 at low
  simp [ua,ux,ne,low] at le

theorem exchange (a x y : Fin n) (aa : a ∈ A) (xa : x ∈ A) (yb : y ∈ B)
    (ap : a ∉ ({p,q} : Nodes n)) (xp : x ∉ ({p,q} : Nodes n))
    (ne : a ≠ x) (miss : G.adj a x ≠ true)
    (ha : 1 ≤ degreeOn G A a) (hx : 1 ≤ degreeOn G A x)
    (ya : G.adj y a = true) (yx : G.adj y x = true)
    (stable : ∀ z ∈ B, degreeOn G A z = 2 → z ∈ anchors G {p,q} B) :
    ∃ z ∈ B, z ≠ y ∧ G.adj z y ≠ true ∧
      ((degreeOn G A z = 2 ∧ (G.adj z a = true ∨ G.adj z x = true)) ∨
       (degreeOn G A z = 3 ∧ G.adj z a = true ∧ G.adj z x = true)) := by
  obtain ⟨z,zb,zy,h⟩ := S.exchangeRaw a x y aa xa yb ap xp ne miss ha hx ya yx
  rcases h with ⟨lo,e,pair⟩ | ⟨d,za,zx,off⟩
  · refine ⟨z,zb,zy,?_,Or.inl ⟨lo,e⟩⟩
    intro hit
    exact S.anchorMiss a x z ap xp aa xa ne (stable z zb lo) lo (pair hit).1 (pair hit).2
  · exact ⟨z,zb,zy,off,Or.inr ⟨d,za,zx⟩⟩

end Solo
#print axioms Solo.exchangeLoss
#print axioms Solo.exchangeRaw
#print axioms Solo.anchorMiss
#print axioms Solo.exchange
end Formal384b.Anchored
