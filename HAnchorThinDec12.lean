module

public import HAnchorFactsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

theorem keepInsert (G : Graph n) (T : Nodes n) (x y : Fin n)
    (out : x ∉ T) (safe : 2 ≤ off G T y)
    (miss : off G T y = 2 → G.adj y x ≠ true) :
    2 ≤ off G (insert x T) y := by
  have eq := degreeOff G (insert x T) y
  rw [degreeAdd G T x y out] at eq
  have old := degreeOff G T y
  by_cases low : off G T y = 2
  · rw [bitOff G y x (miss low)] at eq
    omega
  · have le := bitLe G y x
    omega

namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem small (T : Nodes n) (ok : ∀ x ∈ T, 2 ≤ off G T x) : T.card ≤ m+1 := by
  have legal (x : Fin n) (xt : x ∈ T) : Avoids G T x := by
    have many : 1 < (nbr G (Finset.univ \ T) x).card := ok x xt
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp many
    obtain ⟨uo,xu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vo,xv⟩ := Finset.mem_filter.mp hv
    exact ⟨u,v,ne,xu,xv,(Finset.mem_sdiff.mp uo).2,(Finset.mem_sdiff.mp vo).2⟩
  obtain ⟨_,_,_,gm⟩ := restrictOmit G T T.card (Nat.le_refl _) legal
  have tight := S.C.tight
  have h := S.h
  have bad := S.fail
  omega

theorem smallFree (T : Nodes n) (sub : T ⊆ actualHigh G)
    (free : ∀ x ∈ T, x ∉ ({p,q} : Nodes n))
    (ok : ∀ x ∈ T, 2 ≤ off G T x) : T.card ≤ m := by
  have out : t ∉ T := fun h => S.tOut (sub h)
  have le := S.small (insert t T) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with e | h
    · subst x
      have keep (y : Fin n) (ty : G.adj t y = true) : y ∉ insert t T := by
        intro k
        rcases Finset.mem_insert.mp k with eq | k
        · exact edgeNe G ty eq.symm
        · exact free y k ((S.tipEdge y).mp ty)
      have tp : G.adj t p = true := (S.tipEdge p).mpr (by simp)
      have tq : G.adj t q = true := (S.tipEdge q).mpr (by simp)
      exact twoGuards S.ne tp tq (keep p tp) (keep q tq)
    · exact keepInsert G T t x out (ok x h)
        (fun _ e => free x h ((S.tipEdge x).mp ((G.symm _ _).trans e))))
  rw [Finset.card_insert_of_notMem out] at le
  omega

/-- A can be blocked only by an opposite vertex with exactly two
crossing guards, including possibly an anchor. -/
theorem thinA (x : Fin n) (xa : x ∈ A) (out : x ∉ ({p,q} : Nodes n))
    (clear : ∀ y ∈ B, degreeOn G A y = 2 → G.adj y x ≠ true) : Thin G B x := by
  apply (thinOff _ _ _).mpr
  by_contra many
  have xb := S.cut.toRule.out xa
  have sub : insert x B ⊆ actualHigh G := Finset.insert_subset (S.aHigh xa) S.bHigh
  have free (y : Fin n) (hy : y ∈ insert x B) : y ∉ ({p,q} : Nodes n) := by
    rcases Finset.mem_insert.mp hy with e | h
    · subst y; exact out
    · exact S.bOff h
  have le := S.smallFree _ sub free (by
    intro y hy
    apply keepInsert G B x y xb
    · rcases Finset.mem_insert.mp hy with e | h
      · subst y; omega
      · exact S.bSafe h
    · rcases Finset.mem_insert.mp hy with e | h
      · subst y; simp [G.loopless]
      · rw [S.offB h]
        exact clear y h)
  rw [Finset.card_insert_of_notMem xb,S.bSize] at le
  omega

/-- On B the pins themselves are excluded; only a free fragile
vertex on A can block the extra omission. -/
theorem thinB (x : Fin n) (xb : x ∈ B) (out : x ∉ anchors G {p,q} B)
    (clear : ∀ y ∈ flimsy G A B {p,q}, G.adj y x ≠ true) : Thin G A x := by
  apply (thinOff _ _ _).mpr
  by_contra many
  have xa := S.cut.toRule.swap.out xb
  have le := S.small (insert x A) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with e | ya
    · subst y
      exact keepInsert G A x x xa (by omega) (by simp [G.loopless])
    by_cases pin : y ∈ ({p,q} : Nodes n)
    · obtain ⟨z,zb,zx,yz⟩ := (S.movableB xb out).2 y pin
      have zt : z ≠ t := by intro e; subst z; exact S.tOut (S.bHigh zb)
      have tx : t ≠ x := by intro e; subst x; exact S.tOut (S.bHigh xb)
      have zo : z ∉ insert x A := fun h =>
        (Finset.mem_insert.mp h).elim zx (S.cut.toRule.swap.out zb)
      have to' : t ∉ insert x A := fun h =>
        (Finset.mem_insert.mp h).elim tx (fun ta => S.tOut (S.aHigh ta))
      exact twoGuards zt yz ((G.symm _ _).trans ((S.tipEdge y).mpr pin)) zo to'
    · apply keepInsert G A x y xa (S.aSafe ya)
      rw [S.offA ya pin]
      intro d
      exact clear y (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ya,pin⟩,d⟩))
  rw [Finset.card_insert_of_notMem xa,S.aSize] at le
  omega

end Solo
#print axioms Solo.smallFree
#print axioms Solo.thinA
#print axioms Solo.thinB
end Formal384b.Anchored
