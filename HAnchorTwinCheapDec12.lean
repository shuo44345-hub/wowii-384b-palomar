module

public import HAnchorTwinPoolReviewDec12
public import HAnchorSinglePools

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BlueDuo
variable (F : BlueDuo S a c u v)

noncomputable def mates (_ : BlueDuo S a c u v) : Nodes n := ({u,v} : Nodes n) \ S.X
noncomputable def delta : Nat := F.mates.card
noncomputable def M : Nat := 2*m - 4 - S.X.card - F.delta

include F

theorem anchorCap : S.X.card ≤ 1 := S.x_le_l.trans F.lOne

theorem deltaLe : F.delta ≤ 2 := by
  have sub : F.mates ⊆ ({u,v} : Nodes n) := Finset.sdiff_subset
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le u {v})
  rw [Finset.card_singleton] at le
  exact le

theorem minM : 2*m - 7 ≤ F.M := by
  have xc := F.anchorCap
  have dc := F.deltaLe
  unfold M
  omega

theorem mateSub : F.mates ⊆ B \ S.T := by
  intro b hb
  obtain ⟨pair,bx⟩ := Finset.mem_sdiff.mp hb
  rw [Finset.mem_insert,Finset.mem_singleton] at pair
  rcases pair with e|e
  · subst b
    exact Finset.mem_sdiff.mpr ⟨F.left.gb,fun h => bx (F.tight h F.left.ne.symm F.cu.symm)⟩
  subst b
  exact Finset.mem_sdiff.mpr ⟨F.right.gb,fun h => bx (F.tight h F.av.symm F.right.ne.symm)⟩

theorem noMateEdge {i} (im : i ∈ F.mates) {b} (bn : b ∈ B \ S.T) :
    G.adj i b ≠ true := by
  intro edge
  have ib := (Finset.mem_sdiff.mp (F.mateSub im)).1
  obtain ⟨bb,off⟩ := Finset.mem_sdiff.mp bn
  obtain ⟨pair,ix⟩ := Finset.mem_sdiff.mp im
  have thin := S.quiet F.left.zero i ib ix
  rw [Finset.mem_insert,Finset.mem_singleton] at pair
  rcases pair with e|e
  · subst i
    have eq := thin b a edge ((G.symm _ _).trans F.left.fg)
      (S.cut.toRule.swap.out bb) (S.cut.toRule.swap.out F.left.fb)
    exact off (eq.symm ▸ F.left.ft)
  subst i
  have eq := thin b c edge ((G.symm _ _).trans F.right.fg)
    (S.cut.toRule.swap.out bb) (S.cut.toRule.swap.out F.right.fb)
  exact off (eq.symm ▸ F.right.ft)

theorem cheap (x) (xu : x ∈ S.unexposed) : G.trianglesAt x ≤ F.M := by
  let N := B \ S.T
  let V := N \ F.mates
  have vs : V ⊆ B := Finset.sdiff_subset.trans Finset.sdiff_subset
  have le := FreeEar.count_active G N V (fun i h j k e =>
    Finset.mem_sdiff.mpr ⟨h,fun im => F.noMateEdge im k e⟩)
  have size : N.card + S.T.card = m := (Finset.card_sdiff_add_card_eq_card S.tb).trans S.bSize
  have diff : V.card + F.delta = N.card := Finset.card_sdiff_add_card_eq_card F.mateSub
  have low := S.width
  have small := F.deltaLe
  have xc := F.anchorCap
  have ts := F.tSize
  have rest := Finset.card_le_card F.restAnchor
  have bound := SingleA.Frame.smallPool G V S.X 1 (by omega) xc
    (fun i h off => (S.quiet F.left.zero i (vs h) off).internal (S.cut.apart.symm.mono_left vs))
  obtain ⟨xp,xe⟩ := Finset.mem_sdiff.mp xu
  have pay : G.trianglesAt x ≤ edgeCount G N + N.card :=
    (S.a_pool x (S.unexposedA xu) (Finset.mem_sdiff.mp xp).2 xe).bound
  unfold M
  omega

#print axioms cheap

end BlueDuo
end Formal384b.Anchored
