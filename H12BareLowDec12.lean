module

public import H11NativeLonePairDec12

@[expose] public section

/-! Physical reduction independent of how the residual finite lemma is proved.
No role table, anchor choice, induced vertex rank or proof certificate appears
in a completed endpoint.  Low sites may have edges among themselves. -/
namespace Formal384b.H12Bare
open H11Rank (degreeOn)
open H11SinglePendant (actualHigh actualHighCard memHigh degreeLower edgeNe)
variable {n : Nat}

def Core (n : Nat) : Prop :=
  ∀ (G : Graph n) (H : Finset (Fin n)) (s z : Fin n),
    s ∈ H → H.card = 12 → z ∉ H → G.adj s z = true →
    13 ≤ triangleValueCount G → (∀ v, v ∉ H → G.trianglesAt v = 0) →
    (∀ x ∈ H.erase s, 3 ≤ degreeOn G H x) →
    (∀ x ∈ H.erase s, G.adj s x = true → degreeOn G H x ≠ 3) →
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7

theorem internal_degree (G : Graph n) (H : Finset (Fin n)) (x : Fin n)
    (h : ∀ y, G.adj x y = true → y ∈ H) : degreeOn G H x = G.degree x := by
  let L := (List.finRange n).filter (G.adj x)
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have eq : L.toFinset = H.filter (fun y => G.adj x y = true) := by
    ext y
    constructor
    · intro hy
      have e := (List.mem_filter.mp (List.mem_toFinset.mp hy)).2
      exact Finset.mem_filter.mpr ⟨h y e,e⟩
    · intro hy
      exact List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_finRange _,(Finset.mem_filter.mp hy).2⟩)
  unfold degreeOn
  rw [← eq,List.toFinset_card_of_nodup nd]
  rfl

theorem count_le (G : Graph n) (H : Finset (Fin n))
    (zero : ∀ v, v ∉ H → G.trianglesAt v = 0) :
    triangleValueCount G ≤ H.card + 1 := by
  let L := (List.finRange n).map G.trianglesAt
  have sub : (distinctValues L).toFinset ⊆ insert 0 (H.image G.trianglesAt) := by
    intro t ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ((mem_distinctValues t L).mp (List.mem_toFinset.mp ht))
    by_cases hv : v ∈ H
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
    · exact Finset.mem_insert.mpr (Or.inl (zero v hv))
  have cap := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [List.toFinset_card_of_nodup (distinctValues_nodup L)] at cap
  exact cap.trans (Nat.add_le_add_right Finset.card_image_le 1)

theorem reduction (core : Core n) (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (twelve : H.card = 12) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (only : ∀ x ∈ H, ∀ y, y ∉ H → G.adj x y = true → x = s)
    (many : ∀ x ∈ H, x ≠ s → 3 ≤ G.degree x)
    (strict : ∀ x ∈ H, G.adj s x = true → 4 ≤ G.degree x) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have transfer (x : Fin n) (hx : x ∈ H.erase s) : degreeOn G H x = G.degree x := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    apply internal_degree
    intro y edge
    by_contra off
    exact ne (only x mem y off edge)
  have floor (x : Fin n) (hx : x ∈ H.erase s) : 3 ≤ degreeOn G H x := by
    rw [transfer _ hx]
    exact many x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
  have nocub (x : Fin n) (hx : x ∈ H.erase s) (e : G.adj s x = true) :
      degreeOn G H x ≠ 3 := by
    rw [transfer _ hx]
    exact Nat.ne_of_gt (strict x (Finset.mem_erase.mp hx).2 e)
  obtain ⟨O,ok,card,bound⟩ := core G H s z hs twelve hz sz q zero floor nocub
  have size := cardinal_complement O
  have cap := count_le G H zero
  exact ⟨⟨complement O,(omittable_complement_iff G O).mp ok,by omega⟩,by omega⟩

theorem with_high (core : Core n) (G : Graph n) (s z : Fin n)
    (high : G.highCount = 12) (hs : 3 ≤ G.degree s) (hz : G.degree z ≤ 2)
    (sz : G.adj s z = true) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : ∀ x, 3 ≤ G.degree x → ∀ y, G.degree y ≤ 2 → G.adj x y = true → x = s)
    (noCubic : ∀ x, G.adj s x = true → G.degree x ≠ 3) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have low (y : Fin n) (hy : y ∉ actualHigh G) : G.degree y ≤ 2 := by
    rw [memHigh] at hy
    omega
  refine reduction core G (actualHigh G) s z ((memHigh G s).mpr hs)
    ((actualHighCard G).trans high) ?_ sz q (fun v hv => zero v (low _ hv))
    (fun x hx y hy => only x ((memHigh G x).mp hx) y (low _ hy))
    (fun x hx _ => (memHigh G x).mp hx) ?_
  · rw [memHigh]
    omega
  · intro x hx e
    have p := (memHigh G x).mp hx
    have h := noCubic x e
    omega

theorem one_leaf (core : Core 13) (G : Graph 13) (s z : Fin 13)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1) (sz : G.adj s z = true)
    (many : ∀ x, x ≠ z → x ≠ s → 3 ≤ G.degree x)
    (noCubic : ∀ x, G.adj s x = true → G.degree x ≠ 3) :
    (∃ D : VertexSet 13, TwoDominating G D ∧ cardinal D = 6) ∧
    gammaTwo G ≤ 13 - (triangleValueCount G + 1) / 2 := by
  let H := (Finset.univ : Finset (Fin 13)).erase z
  have ne := edgeNe G sz
  have no (x : Fin 13) (hx : x ∈ H) := (Finset.mem_erase.mp hx).1
  have off (y : Fin 13) (hy : y ∉ H) : y = z := by simpa [H] using hy
  have zero : G.trianglesAt z = 0 := by
    have bound := G.two_mul_trianglesAt_le_degree_product z
    rw [leaf] at bound
    omega
  have only (x : Fin 13) (_ : x ∈ H) (y : Fin 13) (hy : y ∉ H)
      (e : G.adj x y = true) : x = s := by
    rw [off y hy] at e
    by_contra diff
    have pair : ({x,s} : Finset (Fin 13)).card = 2 := by simp [diff]
    have two : 2 ≤ G.degree z := by
      rw [← pair]
      apply degreeLower
      intro t ht
      rcases (show t = x ∨ t = s by simpa using ht) with rfl | rfl
      · exact (G.symm _ _).trans e
      · exact (G.symm _ _).trans sz
    omega
  have hs : s ∈ H := by simp [H,ne]
  have twelve : H.card = 12 := by simp [H]
  have hz : z ∉ H := by simp [H]
  refine reduction core G H s z hs twelve hz sz (by omega)
    (fun y hy => by rw [off y hy]; exact zero) only
    (fun x hx h => many x (no x hx) h) ?_
  intro x hx e
  have p := many x (no x hx) (edgeNe G e).symm
  have h := noCubic x e
  omega

#print axioms reduction
#print axioms with_high
#print axioms one_leaf
end Formal384b.H12Bare
