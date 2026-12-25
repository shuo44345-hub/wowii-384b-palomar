module

public import Q13K7BareRosterDec12

@[expose] public section

/-! The geometric input can be stated without selecting either of the
root labels: nine possibilities are what remains outside the ear, its
two neighbors and the leaf. Exactly seven of them have no common
neighbor with the ear. -/
namespace Formal384b.K7IntrinsicAstra
open K7PhysicalRank (V hit hit_symm silent_actual_leaf count_zero native_rank_as_pairs pairCount_eq_pairs)
open K7PhysicalMiddle (leaf_rank ranks_injective)
open K7Bare (unguarded)
set_option maxHeartbeats 300000

def remote (G : Graph 13) (z v : V) : Finset V :=
  (Finset.univ : Finset V).filter fun u =>
    u ≠ z ∧ u ≠ v ∧ G.adj v u = false ∧
    ∀ w : V, G.adj v w = true → G.adj u w = false

theorem select_pair (G : Graph 13) (v : V) (deg : G.degree v = 2) :
    ∃ a b, a ≠ b ∧ (G.adj v a = true ∧ G.adj v b = true) ∧
      ∀ u, G.adj v u = true → u = a ∨ u = b := by
  let L := (List.finRange 13).filter (G.adj v)
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange 13)
  have two : L.toFinset.card = 2 := (List.toFinset_card_of_nodup nd).trans deg
  obtain ⟨a,b,ab,h⟩ := Finset.card_eq_two.mp two
  have iffM (u : V) : G.adj v u = true ↔ u = a ∨ u = b := by
    have iffL : u ∈ L.toFinset ↔ G.adj v u = true := by simp [L]
    rw [h] at iffL
    simpa using iffL.symm
  exact ⟨a,b,ab,⟨(iffM _).mpr (Or.inl rfl),(iffM _).mpr (Or.inr rfl)⟩,
    fun u => (iffM u).mp⟩

theorem no_leaf_root (G : Graph 13) (z v w : V) (q : triangleValueCount G = 13)
    (leaf : G.degree z = 1) (deg : G.degree v = 2)
    (limit : ∀ u, G.adj v u = true → u = z ∨ u = w) : False := by
  have zero : G.trianglesAt v = 0 := by
    rw [native_rank_as_pairs, pairCount_eq_pairs]
    apply count_zero
    rintro ⟨x,y⟩
    change hit G v x y = false
    cases hx : G.adj v x with
    | false => simp [hit,hx]
    | true =>
      cases hy : G.adj v y with
      | false => simp [hit,hy]
      | true =>
        rcases limit x hx with xz | xw
        · subst x
          exact silent_actual_leaf G z v y leaf
        rcases limit y hy with yz | yw
        · subst y
          exact (hit_symm G v x z).trans (silent_actual_leaf G z v x leaf)
        · rw [xw,yw]
          simp [hit,G.loopless]
  have same := ranks_injective G q (zero.trans (leaf_rank G z leaf).symm)
  have bad : (1:Nat) = 2 := leaf.symm.trans ((congrArg G.degree same.symm).trans deg)
  exact (by decide : (1:Nat) ≠ 2) bad

theorem equals_unguarded (G : Graph 13) (z v a b : V)
    (edges : G.adj v a = true ∧ G.adj v b = true)
    (ear : ∀ u, G.adj v u = true → u = a ∨ u = b) :
    remote G z v = unguarded G a b z v := by
  ext u
  simp only [remote,unguarded,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨uz,uv,vu,miss⟩
    have neq (w : V) (e : G.adj v w = true) : u ≠ w := by
      intro h
      rw [h,e] at vu
      exact Bool.noConfusion vu
    exact ⟨by simp [neq _ edges.1,neq _ edges.2,uz],uv,miss a edges.1,miss b edges.2⟩
  · rintro ⟨away,uv,ua,ub⟩
    have uz : u ≠ z := fun eq => away (by simp [eq])
    have vu : G.adj v u = false := by
      cases h : G.adj v u with
      | false => rfl
      | true =>
        rcases ear u h with e | e <;> exact False.elim (away (by simp [e]))
    refine ⟨uz,uv,vu,?_⟩
    intro w hw
    rcases ear w hw with e | e
    · rw [e]; exact ua
    · rw [e]; exact ub

theorem intrinsic_roots (G : Graph 13) (z v : V) (q : triangleValueCount G = 13)
    (leaf : G.degree z = 1) (deg : G.degree v = 2) (size : (remote G z v).card = 7) :
    ∃ a b, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
      (G.adj v a = true ∧ G.adj v b = true) ∧
      (∀ u, G.adj v u = true → u = a ∨ u = b) ∧
      (unguarded G a b z v).card = 7 := by
  obtain ⟨a,b,ab,edges,ear⟩ := select_pair G v deg
  have az : a ≠ z := by
    intro e
    apply no_leaf_root G z v b q leaf deg
    intro u hu
    exact (ear u hu).imp (fun h => h.trans e) id
  have bz : b ≠ z := by
    intro e
    apply no_leaf_root G z v a q leaf deg
    intro u hu
    exact (ear u hu).elim Or.inr (fun h => Or.inl (h.trans e))
  rw [equals_unguarded G z v a b edges ear] at size
  exact ⟨a,b,ab,az,bz,edges,ear,size⟩

#print axioms no_leaf_root
#print axioms intrinsic_roots
end Formal384b.K7IntrinsicAstra
