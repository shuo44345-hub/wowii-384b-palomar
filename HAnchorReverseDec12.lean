module

public import HAnchorCountsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem rootOff (z : Fin n) (zp : z ∈ ({p,q} : Nodes n)) :
    off G A z = degreeOn G B z + 1 := by
  have tx := (S.tipEdge z).mpr zp
  have pin : z ∈ contacts G t := by rw [S.pair]; exact zp
  have eq : nbr G (Finset.univ \ A) z = insert t (nbr G B z) := by
    ext v
    constructor
    · intro h
      obtain ⟨vo,zv⟩ := Finset.mem_filter.mp h
      by_cases hi : v ∈ actualHigh G
      · rw [← S.cut.cover] at hi
        have vb := (Finset.mem_union.mp hi).resolve_left (Finset.mem_sdiff.mp vo).2
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨vb,zv⟩))
      · exact Finset.mem_insert.mpr (Or.inl (uniqueLow S.C S.two pin v zv hi))
    · intro h
      rcases Finset.mem_insert.mp h with e | k
      · subst v
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun ta => S.tOut (S.aHigh ta)⟩,(G.symm _ _).trans tx⟩
      · obtain ⟨vb,zv⟩ := Finset.mem_filter.mp k
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,S.cut.toRule.swap.out vb⟩,zv⟩
  change (nbr G (Finset.univ \ A) z).card = (nbr G B z).card + 1
  rw [eq,Finset.card_insert_of_notMem (show t ∉ nbr G B z from
    fun h => S.tOut (S.bHigh (Finset.mem_filter.mp h).1))]

theorem reverseLoss (a x y : Fin n) (aa : a ∈ B) (xa : x ∈ B) (yb : y ∈ A)
    (ne : a ≠ x) (miss : G.adj a x ≠ true)
    (ha : 1 ≤ degreeOn G B a) (hx : 1 ≤ degreeOn G B x)
    (ya : G.adj y a = true) (yx : G.adj y x = true) :
    ∃ z ∈ A, z ≠ y ∧ off G A z + bit G z y < 2 + bit G z a + bit G z x := by
  let T := insert a (insert x (A.erase y))
  have ab := S.cut.toRule.swap.out aa
  have xb := S.cut.toRule.swap.out xa
  have yout : y ∉ T := by simp [T,edgeNe G ya,edgeNe G yx]
  have xo : x ∉ A.erase y := fun h => xb (Finset.mem_erase.mp h).2
  have ao : a ∉ insert x (A.erase y) := fun h =>
    (Finset.mem_insert.mp h).elim ne (fun k => ab (Finset.mem_erase.mp k).2)
  have mate (u : Fin n) (hu : 1 ≤ degreeOn G B u) (yu : G.adj y u = true)
      (ua : G.adj u a ≠ true) (ux : G.adj u x ≠ true) : 2 ≤ off G T u := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (nbr G B u).card from hu)
    obtain ⟨va,uv⟩ := Finset.mem_filter.mp hv
    have vy : v ≠ y := by intro e; subst v; exact S.cut.toRule.swap.out va yb
    apply twoGuards vy uv ((G.symm _ _).trans yu) _ yout
    intro h
    rcases Finset.mem_insert.mp h with e | h
    · subst v; exact ua uv
    rcases Finset.mem_insert.mp h with e | h
    · subst v; exact ux uv
    exact S.cut.toRule.swap.out va (Finset.mem_erase.mp h).2
  by_contra no
  have le := S.small T (by
    intro z zt
    rcases Finset.mem_insert.mp zt with e | h
    · subst z; exact mate a ha ya (by simp [G.loopless]) miss
    rcases Finset.mem_insert.mp h with e | h
    · subst z; exact mate x hx yx (by rw [G.symm]; exact miss) (by simp [G.loopless])
    obtain ⟨zy,zb⟩ := Finset.mem_erase.mp h
    have left : 2 + bit G z a + bit G z x ≤ off G A z + bit G z y :=
      le_of_not_gt (fun less => no ⟨z,zb,zy,less⟩)
    have old := degreeOff G A z
    have new := degreeOff G T z
    change degreeOn G (insert a (insert x (A.erase y))) z + off G T z = _ at new
    rw [degreeAdd G _ a z ao,degreeAdd G _ x z xo] at new
    have rm := degreeAdd G (A.erase y) y z (Finset.notMem_erase _ _)
    rw [Finset.insert_erase yb] at rm
    omega)
  unfold T at le
  rw [Finset.card_insert_of_notMem ao,Finset.card_insert_of_notMem xo,
    Finset.card_erase_of_mem yb,S.aSize] at le
  omega

theorem reverseRaw (a x y : Fin n) (aa : a ∈ B) (xa : x ∈ B) (yb : y ∈ A)
    (ne : a ≠ x) (miss : G.adj a x ≠ true)
    (ha : 1 ≤ degreeOn G B a) (hx : 1 ≤ degreeOn G B x)
    (ya : G.adj y a = true) (yx : G.adj y x = true) :
    ∃ z ∈ A, z ≠ y ∧
      ((off G A z = 2 ∧ (G.adj z a = true ∨ G.adj z x = true) ∧
        (G.adj z y = true → G.adj z a = true ∧ G.adj z x = true)) ∨
       (off G A z = 3 ∧ G.adj z a = true ∧ G.adj z x = true ∧ G.adj z y ≠ true)) := by
  obtain ⟨z,zb,ne',loss⟩ := S.reverseLoss a x y aa xa yb ne miss ha hx ya yx
  have safe := S.aSafe zb
  have a1 := bitLe G z a
  have x1 := bitLe G z x
  refine ⟨z,zb,ne',?_⟩
  by_cases lo : off G A z = 2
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

theorem reverseExchange (a x y : Fin n) (aa : a ∈ B) (xa : x ∈ B) (yb : y ∈ A)
    (ap : a ∉ S.X) (xp : x ∉ S.X)
    (ne : a ≠ x) (miss : G.adj a x ≠ true)
    (ha : 1 ≤ degreeOn G B a) (hx : 1 ≤ degreeOn G B x)
    (ya : G.adj y a = true) (yx : G.adj y x = true) :
    ∃ z ∈ A, z ≠ y ∧
      ((z ∈ flimsy G A B {p,q} ∧ (G.adj z a = true ∨ G.adj z x = true) ∧
        (G.adj z y = true → G.adj z a = true ∧ G.adj z x = true)) ∨
       (off G A z = 3 ∧ G.adj z a = true ∧ G.adj z x = true ∧ G.adj z y ≠ true)) := by
  obtain ⟨z,za,zy,h⟩ := S.reverseRaw a x y aa xa yb ne miss ha hx ya yx
  refine ⟨z,za,zy,?_⟩
  rcases h with ⟨d,e,both⟩ | k
  · left
    refine ⟨?_,e,both⟩
    by_cases pin : z ∈ ({p,q} : Nodes n)
    · have off := S.rootOff z pin
      have one : z ∈ S.L := Finset.mem_filter.mpr ⟨pin,by omega⟩
      rcases e with za | zx
      · exact False.elim (ap (S.light one aa za))
      · exact False.elim (xp (S.light one xa zx))
    · rw [S.offA za pin] at d
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨za,pin⟩,d⟩
  · exact Or.inr k

end Solo
#print axioms Solo.rootOff
#print axioms Solo.reverseLoss
#print axioms Solo.reverseExchange
end Formal384b.Anchored
