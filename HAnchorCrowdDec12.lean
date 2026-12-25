module

public import HAnchorTwiceDec12
public import HAnchorLeavesDec12
public import HAnchorCollision

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

/-- Every edge in the A part of a B-link, except those internal
to its centers, supplies a separate independent leaf. -/
theorem crowdedLink (z : Fin n) (zb : z ∈ B) (D : Nodes n)
    (cover : ∀ x ∈ nbr G A z, x ∉ D → x ∉ ({p,q} : Nodes n) ∧ x ∉ S.E) :
    ∃ U ⊆ A, (∀ x ∈ U, ∀ y ∈ U, G.adj x y ≠ true) ∧ Double G A B U ∧
      edgeCount G (nbr G A z) ≤ edgeCount G D + U.card := by
  let N := nbr G A z
  have sub : N ⊆ A := Finset.filter_subset _ _
  have small (x : Fin n) (xn : x ∈ N) (xd : x ∉ D) : degreeOn G N x ≤ 1 :=
    (degreeMono G sub x).trans
      ((S.a_thin x (sub xn) (cover x xn xd).1 (cover x xn xd).2).internal S.cut.apart)
  obtain ⟨U,un,off,active,free,edges⟩ := leaves G N D small
  refine ⟨U,un.trans sub,free,?_,edges⟩
  intro x xu y yu ne
  obtain ⟨xp,xe⟩ := cover x (un xu) (off x xu)
  obtain ⟨yp,ye⟩ := cover y (un yu) (off y yu)
  exact S.blockTwice x y z (sub (un xu)) (sub (un yu)) zb xp yp ne (free x xu y yu)
    ((active x xu).trans (degreeMono G sub x)) ((active y yu).trans (degreeMono G sub y))
    (Finset.mem_filter.mp (un xu)).2 (Finset.mem_filter.mp (un yu)).2 xe ye

theorem linkLimit (zero : (flimsy G A B {p,q}).card = 0)
    (none : S.X.card = 0) (z : Fin n) (zb : z ∈ B) (D : Nodes n)
    (cover : ∀ x ∈ nbr G A z, x ∉ D → x ∉ ({p,q} : Nodes n) ∧ x ∉ S.E) :
    edgeCount G (nbr G A z) ≤ edgeCount G D + 3 := by
  obtain ⟨U,ua,free,both,edges⟩ := S.crowdedLink z zb D cover
  by_contra large
  obtain ⟨L,lu,size⟩ := Finset.exists_subset_card_eq (show 4 ≤ U.card by omega)
  apply S.noFour L (lu.trans ua) size
    (fun x xl y yl => free x (lu xl) y (lu yl))
    (fun x xl y yl => both x (lu xl) y (lu yl))
  intro y yb
  apply S.quiet zero y yb
  rw [Finset.card_eq_zero.mp none]
  exact Finset.notMem_empty _

theorem anchorlessRank (zero : (flimsy G A B {p,q}).card = 0)
    (stable : S.T ⊆ S.X) (none : S.X.card = 0)
    (z : Fin n) (zb : z ∈ B) (zx : z ∉ S.X) : G.trianglesAt z ≤ m+5 := by
  have e0 : S.E.card = 0 := by
    have le := (S.e_le_t stable).trans (Finset.card_le_card stable)
    omega
  have edges := S.linkLimit zero none z zb {p,q} (by
    intro x _ xp
    exact ⟨xp,by rw [Finset.card_eq_zero.mp e0]; exact Finset.notMem_empty _⟩)
  rw [pairEdges G p q S.ne] at edges
  have bit := bitLe G p q
  have rank := ((S.quiet zero z zb zx).restrict (S := nbr G A z)
    (fun y ya zy => Finset.mem_filter.mpr ⟨ya,zy⟩)).bound
  have size : (nbr G A z).card ≤ A.card := Finset.card_filter_le _ _
  rw [S.aSize] at size
  omega

end Solo
#print axioms Solo.crowdedLink
#print axioms Solo.linkLimit
#print axioms Solo.anchorlessRank
end Formal384b.Anchored
