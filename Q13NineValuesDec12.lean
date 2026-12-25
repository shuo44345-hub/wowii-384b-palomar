module

public import Q13NineEncodeDec12

@[expose] public section

namespace Formal384b.Q13NineMap
open Q13Nine (I total_degree)
open Q13NineWord (span triangles rk dg outside card)
open Q13SixWord (Rel length_map onBit)
open K7PhysicalRank (one count count_append count_map pairs pairCount pairCount_eq_pairs
  pairCount_map pairCount_perm)
open H11Rank (degreeOn)
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
def sortedProduct : List (I×I) :=
  (List.finRange 9).flatMap fun x =>
    ((List.finRange 9).filter (fun y => decide (x.val<y.val))).map fun y => (x,y)
theorem actual9sorted : pairs (List.finRange 9) = sortedProduct := by decide +kernel

def hit (G : Graph 9) (v x y : I) := G.adj v x && G.adj v y && G.adj x y
theorem hit_symm (G : Graph 9) (v x y : I) : hit G v x y = hit G v y x := by
  unfold hit
  rw [G.symm x y]
  rw [Bool.and_comm (G.adj v x) (G.adj v y)]

theorem true_filtered_row (G : Graph 9) (v x : I) (l : List I) :
    (l.filter (fun y => decide (x.val<y.val) && G.adj v x && G.adj v y && G.adj x y)).length =
    count (hit G v x) (l.filter (fun y => decide (x.val<y.val))) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    cases a : decide (x.val<y.val) <;> cases b : G.adj v x <;>
      cases c : G.adj v y <;> cases d : G.adj x y <;>
      simp only [List.filter_cons,a,b,c,d] <;>
      simp [count,one,hit,a,b,c,d] at ih ⊢ <;> omega

theorem true_product (G : Graph 9) (v : I) (xs ys : List I) :
    (xs.flatMap (fun x => ys.filter (fun y => decide (x.val<y.val) &&
      G.adj v x && G.adj v y && G.adj x y))).length =
    count (fun p : I×I => hit G v p.1 p.2) (xs.flatMap (fun x =>
      (ys.filter fun y => decide (x.val<y.val)).map fun y => (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,count_append,count_map,true_filtered_row,ih]

theorem native_rank_as_pairs (G : Graph 9) (v : I) :
    G.trianglesAt v = K7PhysicalRank.pairCount (hit G v) (List.finRange 9) := by
  rw [pairCount_eq_pairs,actual9sorted]
  exact true_product G v _ _


private theorem inside (L : List Nat) (p : Nat × Nat) (hp : p ∈ pairs L) :
    p.1 ∈ L ∧ p.2 ∈ L := by
  induction L with
  | nil => simp [pairs] at hp
  | cons x xs ih =>
    rw [pairs] at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hy⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

private theorem count_lengths {α : Type} (f : α → Bool) (xs : List α) :
    count f xs = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [count,one,h,ih,Nat.add_comm]


variable {J : Graph 9} {a : I ≃ I} {M : Rel} {p : Nat}

theorem rank_exact (tracks : Tracks J a M p) (i : Nat) (hi : i < 9) :
    rk M p i = J.trianglesAt (pt a i) := by
  rw [native_rank_as_pairs,pairCount_perm _ (hit_symm J _) (roster a),
      pairCount_map,pairCount_eq_pairs,count_lengths]
  unfold rk card triangles
  apply length_map
  intro r hr
  obtain ⟨hx,hy⟩ := inside _ _ hr
  have x := List.mem_range.mp hx
  have y := List.mem_range.mp hy
  simp only [Nat.testBit_and,tracks i hi _ x,tracks i hi _ y,tracks _ x _ y,hit]

theorem degree_exact (tracks : Tracks J a M p) (i : Nat) (hi : i < 9)
    (L : List Nat) (D : Finset I) (nd : L.Nodup) (bound : ∀ j ∈ L, j < 9)
    (corr : ∀ x, x ∈ D ↔ ∃ j ∈ L, pt a j = x) :
    dg M p i L = degreeOn J D (pt a i) := by
  let predicate := fun j => J.adj (pt a i) (pt a j)
  have tr (j : Nat) (hj : j ∈ L) : (M i j).testBit p = predicate j :=
    tracks i hi j (bound j hj)
  have nd' : (L.filter predicate).Nodup := List.filter_sublist.nodup nd
  unfold dg card degreeOn
  rw [length_map L _ _ p tr,← List.toFinset_card_of_nodup nd']
  apply Finset.card_bij (fun j _ => pt a j)
  · intro j hj
    obtain ⟨jl,edge⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    exact Finset.mem_filter.mpr ⟨(corr _).mpr ⟨j,jl,rfl⟩,edge⟩
  · intro j hj k hk eq
    have jl := (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    have kl := (List.mem_filter.mp (List.mem_toFinset.mp hk)).1
    exact pt_inj a (bound _ jl) (bound _ kl) eq
  · intro x hx
    obtain ⟨xd,edge⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,jl,rfl⟩ := (corr x).mp xd
    exact ⟨j,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨jl,edge⟩),rfl⟩

def flag (a : I ≃ I) (U : Finset I) (i : Nat) : Bool := decide (pt a i ∈ U)

theorem total_exact (tracks : Tracks J a M p) (i : Nat) (hi : i < 9) :
    dg M p i span = J.degree (pt a i) := by
  rw [total_degree]
  apply degree_exact tracks i hi _ _ List.nodup_range (fun _ h => List.mem_range.mp h)
  intro x
  simp only [Finset.mem_univ,List.mem_range,true_iff]
  exact back a x

theorem contact_exact (tracks : Tracks J a M p) (i : Nat) (hi : i < 9) (U : Finset I) :
    dg M p i (outside (flag a U)) = degreeOn J (Finset.univ \ U) (pt a i) := by
  apply degree_exact tracks i hi _ _ (List.filter_sublist.nodup List.nodup_range)
  · intro j hj
    exact List.mem_range.mp (List.mem_filter.mp hj).1
  intro x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := back a x
    have out := (Finset.mem_sdiff.mp hx).2
    exact ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [flag,out]⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa [flag] using (List.mem_filter.mp hj).2⟩

#print axioms rank_exact
#print axioms degree_exact
#print axioms total_exact
#print axioms contact_exact
end Formal384b.Q13NineMap
