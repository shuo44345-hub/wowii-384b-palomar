module

public import HAnchorTwinForceDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w f g : Fin n}
variable {S : Solo m G t p q A B}

namespace BlueDuo
variable (F : BlueDuo S a c u v)

include F

theorem twoMates (many : 2 ≤ F.delta) :
    u ∉ S.X ∧ v ∉ S.X ∧ u ≠ v := by
  have sub : F.mates ⊆ ({u,v} : Nodes n) := Finset.sdiff_subset
  have eq : F.mates = ({u,v} : Nodes n) := Finset.eq_of_subset_of_card_le sub
    ((show ({u,v} : Nodes n).card ≤ 2 by
      have h := Finset.card_insert_le u ({v} : Nodes n)
      rw [Finset.card_singleton] at h; exact h).trans many)
  have um : u ∈ F.mates := by rw [eq]; simp
  have vm : v ∈ F.mates := by rw [eq]; simp
  refine ⟨(Finset.mem_sdiff.mp um).2,(Finset.mem_sdiff.mp vm).2,?_⟩
  intro e
  change 2 ≤ F.mates.card at many
  rw [eq,e] at many
  simp at many

theorem thinPayLeft {x} (xl : x ∈ F.left.R) (free : x ∉ ({p,q} : Nodes n))
    (thin : degreeOn G A x ≤ 1) : G.trianglesAt x ≤ F.M := by
  have quiet : ¬ ∃ w, F.left.Intruder w := fun h => by
    obtain ⟨_,hit⟩ := h; exact F.noIntruder hit
  obtain ⟨cost,more⟩ := F.left.thinBound F.right quiet F.anchorCap F.dis xl free thin
  have width := S.width
  have cap := F.anchorCap
  have mini := F.minM
  by_cases many : 2 ≤ F.delta
  · obtain ⟨_,vx,uv⟩ := F.twoMates many
    have le := more vx F.av.symm uv.symm
    omega
  unfold M
  omega

theorem thinPayRight (quiet : ¬ ∃ w, F.right.Intruder w)
    {x} (xr : x ∈ F.right.R) (free : x ∉ ({p,q} : Nodes n))
    (thin : degreeOn G A x ≤ 1) : G.trianglesAt x ≤ F.M := by
  obtain ⟨cost,more⟩ := F.right.thinBound F.left quiet F.anchorCap F.dis.symm xr free thin
  have width := S.width
  have cap := F.anchorCap
  have mini := F.minM
  by_cases many : 2 ≤ F.delta
  · obtain ⟨ux,_,uv⟩ := F.twoMates many
    have le := more ux F.cu.symm uv
    omega
  unfold M
  omega

theorem exposedFull (few : S.unexposed.card < m - 4 - F.rest.card) :
    F.left.R ∪ F.right.R ⊆ S.E := by
  let T := F.left.R ∪ F.right.R
  have sum := S.unexposedCount
  have bound := F.uncovered
  have cut := Finset.card_sdiff_add_card_inter S.E T
  have four : T.card = 4 := by
    rw [show T = F.left.R ∪ F.right.R from rfl, Finset.card_union_of_disjoint F.dis,
      F.left.rSize,F.right.rSize]
  change (S.E \ T).card ≤ F.rest.card at bound
  have full : S.E ∩ T = T :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  intro x hx
  exact (Finset.mem_inter.mp (show x ∈ S.E ∩ T by rw [full]; exact hx)).1

theorem ordinaryPack (quiet : ¬ ∃ w, F.right.Intruder w) :
    ∃ Y ⊆ A, m-4-F.rest.card ≤ Y.card ∧ ∀ x ∈ Y, G.trianglesAt x ≤ F.M := by
  by_cases plenty : m - 4 - F.rest.card ≤ S.unexposed.card
  · exact ⟨S.unexposed,S.unexposedA,plenty,F.cheap⟩
  have full := F.exposedFull (lt_of_not_ge plenty)
  have off : Disjoint (F.left.R ∪ F.right.R) ({p,q} : Nodes n) :=
    Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp (S.ep (full h))).2)
  obtain ⟨fl,fr⟩ := Finset.disjoint_union_left.mp off
  obtain ⟨x,hx,thin⟩ := F.oneThin quiet fl fr
  have xe := full hx
  have out : x ∉ S.unexposed := fun h => (Finset.mem_sdiff.mp h).2 xe
  have free := Finset.disjoint_left.mp off hx
  refine ⟨insert x S.unexposed,Finset.insert_subset (S.ea xe) S.unexposedA,?_,?_⟩
  · rw [Finset.card_insert_of_notMem out]
    have lu := F.unMin
    omega
  intro y h
  rcases Finset.mem_insert.mp h with e|old
  · subst y
    exact (Finset.mem_union.mp hx).elim (fun xl => F.thinPayLeft xl free thin)
      (fun xr => F.thinPayRight quiet xr free thin)
  exact F.cheap y old

#print axioms thinPayLeft
#print axioms thinPayRight
#print axioms ordinaryPack

end BlueDuo
end Formal384b.Anchored
