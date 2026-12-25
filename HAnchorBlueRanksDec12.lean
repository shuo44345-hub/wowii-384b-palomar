module

public import HAnchorBluePairsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}

/-- A pool with at most four exceptional vertices has at most
two more internal edges than vertices. -/
theorem sparseFour (G : Graph n) (N D : Nodes n)
    (wide : 4 ≤ N.card) (few : D.card ≤ 4)
    (thin : ∀ x ∈ N, x ∉ D → degreeOn G N x ≤ 1) : edgeCount G N ≤ N.card + 2 := by
  have sub : D ∩ N ⊆ N := Finset.inter_subset_right
  have c : (D ∩ N).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans few
  obtain ⟨K,extd,ins,size⟩ := Finset.exists_subsuperset_card_eq sub c wide
  have h := charges G (show Disjoint K (N \ K) from Finset.disjoint_sdiff)
  rw [Finset.union_sdiff_of_subset ins] at h
  have ek := edgeBound G K
  rw [size] at ek
  have row (x : Fin n) (hx : x ∈ N \ K) : degreeOn G N x ≤ 1 := by
    obtain ⟨xn,xk⟩ := Finset.mem_sdiff.mp hx
    exact thin x xn (fun xd => xk (extd (Finset.mem_inter.mpr ⟨xd,xn⟩)))
  have le := Finset.sum_le_sum row
  rw [show (∑ _ ∈ N \ K, (1:Nat)) = (N \ K).card by simp] at le
  have card := Finset.card_sdiff_add_card_eq_card ins
  omega

theorem independentEdges (G : Graph n) (N : Nodes n)
    (empty : ∀ x ∈ N, ∀ y ∈ N, G.adj x y ≠ true) : edgeCount G N = 0 := by
  have row (x : Fin n) (hx : x ∈ N) := FreeEar.isolated G N x (empty x hx)
  have h := Finset.sum_eq_zero row
  rw [twiceEdges] at h
  omega

namespace Blue
variable (F : Blue S f g)
include F

theorem baseA (x : Fin n) (xu : x ∈ S.unexposed) :
    G.trianglesAt x ≤ 2*m-3 := by
  have le := S.unexposedLow F.zero (F.tTwo.trans (by decide)) x xu
  have size := F.kSize
  omega

theorem improvedA (gx : g ∉ S.X) (x : Fin n) (xu : x ∈ S.unexposed) :
    G.trianglesAt x ≤ 2*m-4 := by
  let N := B \ S.T
  have gn : g ∈ N := by
    refine Finset.mem_sdiff.mpr ⟨F.gb,?_⟩
    intro gt
    exact gx (F.kx (Finset.mem_erase.mpr ⟨F.ne.symm,gt⟩))
  have gnbr : degreeOn G N g = 0 := by
    apply FreeEar.isolated
    intro y yn gy
    have eq := F.thin F.gb gx y f gy ((G.symm _ _).trans F.fg)
      (S.cut.toRule.swap.out (Finset.mem_sdiff.mp yn).1) (S.cut.toRule.swap.out F.fb)
    subst y
    exact (Finset.mem_sdiff.mp yn).2 F.ft
  have width := S.width
  have size := F.kSize
  have cap := F.tTwo
  have sz : N.card + S.T.card = m := (Finset.card_sdiff_add_card_eq_card S.tb).trans S.bSize
  have l := Finset.card_erase_of_mem gn
  have sub : N.erase g ⊆ B :=
    (Finset.erase_subset _ _).trans (show N ⊆ B from Finset.sdiff_subset)
  have bound := S.bSparse F.zero _ sub (by omega)
  have eq := H11Strict.edgeErase G gn
  obtain ⟨xp,xe⟩ := Finset.mem_sdiff.mp xu
  have pay : G.trianglesAt x ≤ edgeCount G N + N.card :=
    (S.a_pool x (S.unexposedA xu) (Finset.mem_sdiff.mp xp).2 xe).bound
  omega

theorem tightLow (z : Fin n) (zk : z ∈ F.K) : G.trianglesAt z ≤ m := by
  have zb := S.tb (F.kt zk)
  obtain ⟨x,xl,only⟩ := S.witness (F.kx zk)
  have xa := S.la xl
  have xz := (Finset.mem_filter.mp (show z ∈ nbr G B x by rw [only]; simp)).2
  have zx : G.adj z x = true := (G.symm _ _).trans xz
  let N := insert x (nbr G B z)
  have narrow : Thin G N z := by
    have force (v : Fin n) (zv : G.adj z v = true) (vo : v ∉ N) :
        v ∈ (nbr G A z).erase x := by
      have hi := S.highOnly (S.bHigh zb) (S.bOff zb) v zv
      rw [← S.cut.cover] at hi
      have va : v ∈ A := (Finset.mem_union.mp hi).resolve_right
        (fun vb => vo (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨vb,zv⟩))))
      exact Finset.mem_erase.mpr ⟨fun e => vo (Finset.mem_insert.mpr (Or.inl e)),
        Finset.mem_filter.mpr ⟨va,zv⟩⟩
    have card := Finset.card_erase_of_mem (show x ∈ nbr G A z from Finset.mem_filter.mpr ⟨xa,zx⟩)
    rw [show (nbr G A z).card = 2 from (Finset.mem_filter.mp (F.kt zk)).2] at card
    intro v w zv zw vo wo
    exact Finset.card_le_one.mp card.le v (force v zv vo) w (force w zw wo)
  have independent (v : Fin n) (vn : v ∈ nbr G B z) (w : Fin n) (wn : w ∈ N)
      (vw : G.adj v w = true) : False := by
    obtain ⟨vb,zv⟩ := Finset.mem_filter.mp vn
    rcases Finset.mem_insert.mp wn with e | wh
    · subst w
      have hit : v ∈ nbr G B x := Finset.mem_filter.mpr ⟨vb,(G.symm _ _).trans vw⟩
      rw [only,Finset.mem_singleton] at hit
      exact edgeNe G zv hit.symm
    have out : v ∉ S.X := fun h => edgeNe G zv (Finset.card_le_one.mp S.anchorBound z (F.kx zk) v h)
    have eq := F.thin vb out z w ((G.symm _ _).trans zv) vw (S.cut.toRule.swap.out zb)
      (S.cut.toRule.swap.out (Finset.mem_filter.mp wh).1)
    exact edgeNe G (Finset.mem_filter.mp wh).2 eq
  have no := independentEdges G N (by
    intro v vn w wn vw
    rcases Finset.mem_insert.mp vn with e | hv
    · rcases Finset.mem_insert.mp wn with e' | hw
      · subst v; subst w; simp [G.loopless] at vw
      · exact independent w hw v vn ((G.symm _ _).trans vw)
    · exact independent v hv w wn vw)
  have pay := narrow.bound
  have sub : nbr G B z ⊆ B.erase z := by
    intro y h
    obtain ⟨yb,zy⟩ := Finset.mem_filter.mp h
    exact Finset.mem_erase.mpr ⟨(edgeNe G zy).symm,yb⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem zb,S.bSize] at cap
  have ins : N.card ≤ (nbr G B z).card + 1 := Finset.card_insert_le _ _
  have m6 := S.width
  omega

end Blue
#print axioms sparseFour
#print axioms Blue.improvedA
#print axioms Blue.tightLow
end Formal384b.Anchored
