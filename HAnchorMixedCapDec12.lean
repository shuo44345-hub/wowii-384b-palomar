module

public import HAnchorMixedIntruderDec12
public import HAnchorMixedPoolDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B C : Nodes n} {t p q x u y z : Fin n}

/-- Count one side by retaining the ordinary class, its reserved class and
    the two opposite-center replacements, when the other side has an intruder. -/
theorem replaceCount (G : Graph n) (A U I L J R : Nodes n) (M : Nat)
    (ua : U ⊆ A) (la : L ⊆ A) (iu : I ⊆ U) (ra : R ⊆ A)
    (ul : Disjoint U L) (ur : Disjoint U R)
    (j1 : J.card ≤ 1) (pair : R.card = 2)
    (a : ∀ i ∈ U, i ∉ I → G.trianglesAt i ≤ M)
    (l : ∀ i ∈ L, G.trianglesAt i ≤ M)
    (bonus : J.Nonempty → Disjoint R L ∧ ∀ i ∈ R, G.trianglesAt i ≤ M) :
    U.card + L.card + 2*J.card ≤ (A.filter fun i => G.trianglesAt i ≤ M).card + I.card := by
  let D := (U \ I) ∪ L
  let F := A.filter fun i => G.trianglesAt i ≤ M
  have sub : D ⊆ F := by
    intro i h
    rcases Finset.mem_union.mp h with u|b
    · obtain ⟨iu',out⟩ := Finset.mem_sdiff.mp u
      exact Finset.mem_filter.mpr ⟨ua iu',a i iu' out⟩
    exact Finset.mem_filter.mpr ⟨la b,l i b⟩
  have size : D.card = U.card - I.card + L.card := by
    rw [show D = (U \ I) ∪ L from rfl,Finset.card_union_of_disjoint
      (ul.mono_left Finset.sdiff_subset),Finset.card_sdiff_of_subset iu]
  change U.card + L.card + 2*J.card ≤ F.card + I.card
  by_cases hit : J.Nonempty
  · obtain ⟨rl,low⟩ := bonus hit
    have dis : Disjoint D R :=
      Finset.disjoint_union_left.mpr ⟨ur.mono_left Finset.sdiff_subset,rl.symm⟩
    have lowR : R ⊆ F := fun i h => Finset.mem_filter.mpr ⟨ra h,low i h⟩
    have big := Finset.card_le_card (Finset.union_subset sub lowR)
    rw [Finset.card_union_of_disjoint dis,pair] at big
    omega
  have le := Finset.card_le_card sub
  rw [Finset.not_nonempty_iff_eq_empty.mp hit,Finset.card_empty]
  omega

namespace Frame
variable (D : Frame m G t p q x u y z A B)
include D

theorem uMass : D.U.card + D.toSolo.E.card + 2 = m+1 := by
  have r : ({p,q} : Nodes n) ⊆ A := D.cut.left
  have eq := Finset.card_sdiff_add_card_eq_card D.toSolo.ep
  have two := Finset.card_sdiff_add_card_eq_card r
  rw [D.toSolo.aSize,show ({p,q} : Nodes n).card = 2 by simp [D.ne]] at two
  unfold U
  omega

theorem vMass : D.V.card + D.toSolo.X.card + 2 = m + (D.K ∩ D.toSolo.X).card := by
  have eq : D.V = B \ (D.K ∪ D.toSolo.X) := by
    ext i
    simp only [V,Finset.mem_sdiff,Finset.mem_union,not_or]
    exact ⟨fun ⟨⟨b,x⟩,k⟩ => ⟨b,k,x⟩,fun ⟨b,k,x⟩ => ⟨⟨b,x⟩,k⟩⟩
  have size := Finset.card_sdiff_add_card_eq_card (Finset.union_subset D.kB D.toSolo.xb)
  rw [←eq,D.toSolo.bSize] at size
  have sum := Finset.card_union_add_card_inter D.K D.toSolo.X
  have two := D.kSize
  omega

theorem capClose
    (a : ∀ i ∈ D.U, i ∉ D.IA → G.trianglesAt i ≤ D.M)
    (b : ∀ j ∈ D.V, j ∉ D.IB → G.trianglesAt j ≤ D.M)
    (l : ∀ i ∈ D.toSolo.L, G.trianglesAt i ≤ D.M)
    (s : ∀ j ∈ D.toSolo.T ∩ D.toSolo.X, G.trianglesAt j ≤ D.M) : False := by
  have width := D.width
  have large : 7 ≤ D.M := by unfold M; omega
  have ul : Disjoint D.U D.toSolo.L := Finset.disjoint_left.mpr (fun _ h g =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_filter.mp g).1)
  have ur : Disjoint D.U D.R := Finset.disjoint_left.mpr (fun _ h g =>
    D.unexposed h D.yT (Finset.mem_filter.mp g).2)
  have vt : Disjoint D.V (D.toSolo.T ∩ D.toSolo.X) := Finset.disjoint_left.mpr (fun _ h g =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_inter.mp g).2)
  have vk : Disjoint D.V D.K := Finset.disjoint_left.mpr (fun _ h =>
    (Finset.mem_sdiff.mp h).2)
  have lhs := replaceCount G A D.U D.IA D.toSolo.L D.IB D.R D.M D.Usub D.toSolo.la
    (Finset.filter_subset _ _) D.rA ul ur D.ibSmall D.rSize a l (fun h => by
      obtain ⟨away,cheap⟩ := D.ibHit h
      exact ⟨away.mono_right (Finset.filter_subset _ _),fun i r => (cheap i r).trans large⟩)
  have rhs := replaceCount G B D.V D.IB (D.toSolo.T ∩ D.toSolo.X) D.IA D.K D.M D.Vsub
    (Finset.Subset.trans Finset.inter_subset_left D.toSolo.tb)
    (Finset.filter_subset _ _) D.kB vt vk D.iaSmall D.kSize b s (fun h => by
      obtain ⟨away,cheap⟩ := D.iaHit h
      exact ⟨away.mono_right Finset.inter_subset_right,fun i k => (cheap i k).trans large⟩)
  let F := A.filter fun i => G.trianglesAt i ≤ D.M
  let J := B.filter fun i => G.trianglesAt i ≤ D.M
  have fa : F ⊆ A := Finset.filter_subset _ _
  have jb : J ⊆ B := Finset.filter_subset _ _
  have cap := D.toSolo.cap (F ∪ J) (D.M-1)
    (Finset.union_subset (fa.trans D.toSolo.aHigh) (jb.trans D.toSolo.bHigh)) (by
      intro i hi
      rw [Nat.sub_add_cancel (by omega : 1 ≤ D.M)]
      rcases Finset.mem_union.mp hi with h|h
      · exact (Finset.mem_filter.mp h).2
      exact (Finset.mem_filter.mp h).2)
  rw [Finset.card_union_of_disjoint (D.cut.apart.mono fa jb)] at cap
  have u := D.uMass
  have v := D.vMass
  have e := D.eSize
  have xl := D.toSolo.x_le_l
  unfold F J at cap
  have eq : D.M = 2*m - 5 + (D.K ∩ D.toSolo.X).card + D.IA.card + D.IB.card := rfl
  omega

#print axioms replaceCount
#print axioms capClose

end Frame
end Formal384b.Anchored.Mixed
