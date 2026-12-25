module

public import HAnchorIncidence

@[expose] public section

namespace Formal384b.Anchored
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B L : Nodes n} {t p q : Fin n}

/-- A union of two or three independent points in a three-vertex link
    excludes one or all of its edges, respectively. -/
theorem thinTriple {X J : Nodes n} (three : X.card = 3)
    (sub : J ⊆ X) (many : 2 ≤ J.card)
    (ind : ∀ x ∈ J, ∀ y ∈ J, G.adj x y ≠ true) :
    edgeCount G X ≤ 2 ∧ (J.card = 3 → edgeCount G X = 0) := by
  have tiny (x) (hx : x ∈ J) : degreeOn G X x ≤ 3-J.card := by
    have h : nbr G X x ⊆ X \ J := by
      intro y hy
      obtain ⟨yx,xy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_sdiff.mpr ⟨yx,fun yj => ind x hx y yj xy⟩
    have v := Finset.card_le_card h
    rw [Finset.card_sdiff_of_subset sub,three] at v
    exact v
  constructor
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    have b := edgeBound G (X.erase x)
    rw [Finset.card_erase_of_mem (sub hx),three] at b
    rw [edgeErase G (sub hx)]
    have v := tiny x hx
    omega
  intro size
  have ex : J = X := Finset.eq_of_subset_of_card_le sub (by omega)
  have none (x) (hx : x ∈ X) : degreeOn G X x = 0 := by
    have u := tiny x (ex.symm ▸ hx)
    omega
  have s := Finset.sum_eq_zero none
  rw [twiceEdges] at s
  omega

theorem crowdRanks (la : L ⊆ A) (free : ∀ x ∈ L, ∀ y ∈ L, G.adj x y ≠ true)
    (z : Fin n) (hz : z ∈ crowd G A B L) (thin : Thin G A z) :
    G.trianglesAt z ≤ 5 ∧ (degreeOn G L z = 3 → G.trianglesAt z ≤ 3) := by
  obtain ⟨_,three,many⟩ := Finset.mem_filter.mp hz
  have sub : nbr G L z ⊆ nbr G A z := by
    intro x hx
    obtain ⟨xl,zx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨la xl,zx⟩
  have ind (x) (hx : x ∈ nbr G L z) (y) (hy : y ∈ nbr G L z) :=
    free x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  obtain ⟨small,zero⟩ := thinTriple (X:=nbr G A z) (J:=nbr G L z) three sub many ind
  have bound := (thin.restrict (S := nbr G A z)
    (fun y ya zy => Finset.mem_filter.mpr ⟨ya,zy⟩)).bound
  change (nbr G A z).card = 3 at three
  constructor
  · omega
  intro full
  rw [zero full,three] at bound
  exact bound

namespace Solo
variable (S : Solo m G t p q A B)
include S

theorem noFour (L : Nodes n) (la : L ⊆ A) (size : L.card = 4)
    (free : ∀ x ∈ L, ∀ y ∈ L, G.adj x y ≠ true)
    (both : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      2 ≤ (B.filter (fun z => degreeOn G A z = 3 ∧ G.adj z x = true ∧ G.adj z y = true)).card)
    (thin : ∀ z ∈ B, Thin G A z) : False := by
  have hit : Double G A B L := both
  have h := hit.charge la
  let Z := crowd G A B L
  have high : Z ⊆ actualHigh G := fun _ hz => S.bHigh (Finset.mem_filter.mp hz).1
  have c := S.cap Z 4 high (fun z hz =>
    (crowdRanks la free z hz (thin z (Finset.mem_filter.mp hz).1)).1)
  have d := S.cap (Z.filter (fun z => degreeOn G L z = 3)) 2
    (Finset.Subset.trans (Finset.filter_subset _ _) high) (by
      intro z hz
      obtain ⟨zz,full⟩ := Finset.mem_filter.mp hz
      exact (crowdRanks la free z zz (thin z (Finset.mem_filter.mp zz).1)).2 full)
  rw [size,show Nat.choose 4 2 = 6 by decide] at h
  unfold Z at c d
  omega

#print axioms Formal384b.Anchored.Solo.noFour
end Solo
end Formal384b.Anchored
