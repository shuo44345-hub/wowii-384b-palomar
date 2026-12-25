module

public import Q13K7IntegratedAtlasAstraDec12

@[expose] public section

/-! Genuine site ranks from q=13 and the physical roster. The leaf's
incident edge may go to any vertex; it is never silently deleted from G. -/
namespace Formal384b.K7PhysicalMiddle
open K7PhysicalRank
abbrev Roster := Q13K7ActualMiddle.Roster
set_option maxHeartbeats 300000

theorem distinct_full_nodup (l : List Nat)
    (h : (distinctValues l).length = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have le := length_distinctValues_le l
    simp only [distinctValues, List.length_cons] at h
    split at h
    · omega
    · rename_i ha
      have absent : a ∉ distinctValues l := by simpa using ha
      have tail : (distinctValues l).length = l.length := by simpa using h
      exact List.nodup_cons.mpr ⟨fun x => absent ((mem_distinctValues a l).mpr x), ih tail⟩

theorem ranks_injective (G : Graph 13) (q : triangleValueCount G = 13) :
    Function.Injective G.trianglesAt := by
  have nd := distinct_full_nodup ((List.finRange 13).map G.trianglesAt)
    (by simpa only [triangleValueCount,List.length_map,List.length_finRange] using q)
  intro x y h
  exact List.inj_on_of_nodup_map nd (by simp) (by simp) h

theorem count_zero_on {α : Type} (p : α → Bool) (l : List α)
    (silent : ∀ x ∈ l, p x = false) : count p l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have t := ih (fun y hy => silent y (List.mem_cons_of_mem _ hy))
    simp [count, one, silent x (by simp), t]

theorem leaf_rank (G : Graph 13) (z : V) (leaf : G.degree z = 1) :
    G.trianglesAt z = 0 := by
  rw [native_rank_as_pairs, pairCount_eq_pairs]
  apply count_zero
  rintro ⟨x,y⟩
  change hit G z x y = false
  cases ax : G.adj z x with
  | false => simp [hit, ax]
  | true =>
    cases ay : G.adj z y with
    | false => simp [hit, ay]
    | true =>
      have xy : x = y := unique_of_length_one
        (l := (List.finRange 13).filter (G.adj z)) leaf (by simp [ax]) (by simp [ay])
      subst y
      simp [hit, G.loopless]

theorem trim_non_neighbors (G : Graph 13) (u : V) (l rest : List V)
    (off : ∀ x ∈ rest, G.adj u x = false) :
    pairCount (hit G u) (l ++ rest) = pairCount (hit G u) l := by
  have base : pairCount (hit G u) rest = 0 := by
    induction rest with
    | nil => rfl
    | cons v tail ih =>
      rw [remove_silent _ v _ (fun x => by simp [hit, off v (by simp)])]
      exact ih (fun x hx => off x (List.mem_cons_of_mem _ hx))
  induction l with
  | nil => simpa [pairCount] using base
  | cons v tail ih =>
    have endrow : count (hit G u v) rest = 0 :=
      count_zero_on _ _ (fun x hx => by simp [hit,off x hx])
    simp only [List.cons_append, pairCount, count_append, endrow, Nat.add_zero, ih]

theorem five_rank (G : Graph 13) (F : Roster G) (leaf : G.degree F.z = 1)
    (x : V) (miss : ∀ i ∈ sites, G.adj x (F.site i) = false) :
    G.trianglesAt x = pairCount (hit G x) [F.a,F.b,F.v,F.c,F.d] := by
  have p := K7RosterPermutation.actual_roster_perm F.a F.b F.z F.v F.c F.d F.site F.cover
  have p1 : [F.a,F.b,F.z,F.v,F.c,F.d].Perm [F.a,F.z,F.b,F.v,F.c,F.d] :=
    List.Perm.cons _ (List.Perm.swap _ _ _)
  have p2 : [F.a,F.z,F.b,F.v,F.c,F.d].Perm [F.z,F.a,F.b,F.v,F.c,F.d] :=
    List.Perm.swap _ _ _
  have total := p.trans ((p1.trans p2).append_right (sites.map F.site))
  rw [rank_in_actual_roster G x _ total]
  change pairCount (hit G x) (F.z :: ([F.a,F.b,F.v,F.c,F.d] ++ sites.map F.site)) = _
  rw [remove_silent _ F.z _ (fun y => silent_actual_leaf G F.z x y leaf)]
  apply trim_non_neighbors
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  exact miss i hi

theorem ear_misses (G : Graph 13) (F : Roster G)
    (ear : ∀ u, G.adj F.v u = true → u = F.a ∨ u = F.b)
    (x : V) (hx : x ∉ ({F.a,F.b,F.z} : Finset V)) : G.adj F.v x = false := by
  cases h : G.adj F.v x with
  | false => rfl
  | true =>
    rcases ear x h with e | e <;> exact False.elim (hx (by simp [e]))

theorem four_low_ranks (G : Graph 13) (F : Roster G)
    (q : triangleValueCount G = 13)
    (leaf : G.degree F.z = 1) (ear : ∀ u, G.adj F.v u = true → u = F.a ∨ u = F.b)
    (off : ∀ i ∈ sites, G.adj (F.site i) F.a = false ∧ G.adj (F.site i) F.b = false) :
    G.trianglesAt F.z = 0 ∧ G.trianglesAt F.v = 1 ∧
      ((G.trianglesAt F.a = 2 ∧ G.trianglesAt F.b = 3) ∨
       (G.trianglesAt F.a = 3 ∧ G.trianglesAt F.b = 2)) := by
  have inj := ranks_injective G q
  have zero := leaf_rank G F.z leaf
  have vz : F.v ≠ F.z := by
    intro e
    have deg : G.degree F.v = 1 := by rw [e,leaf]
    exact F.ab (unique_of_length_one (l := (List.finRange 13).filter (G.adj F.v))
      deg (by simp [F.ear.1]) (by simp [F.ear.2]))
  have notZero : G.trianglesAt F.v ≠ 0 := fun h => vz (inj (h.trans zero.symm))
  have vc := ear_misses G F ear F.c F.cOff
  have vd := ear_misses G F ear F.d F.dOff
  have hv := five_rank G F leaf F.v (fun i hi => ear_misses G F ear _ (F.siteOff i hi))
  have veq : G.trianglesAt F.v = one (G.adj F.a F.b) := by
    simpa [pairCount, count, hit, G.loopless, F.ear.1, F.ear.2, vc, vd, one] using hv
  have edge : G.adj F.a F.b = true := by
    cases h : G.adj F.a F.b with
    | true => rfl
    | false => exact False.elim (notZero (by simpa [h, one] using veq))
  have hv1 : G.trianglesAt F.v = 1 := by simpa [edge,one] using veq
  refine ⟨zero,hv1,?_⟩
  have ha := five_rank G F leaf F.a (fun i hi => (G.symm _ _).trans (off i hi).1)
  have hb := five_rank G F leaf F.b (fun i hi => (G.symm _ _).trans (off i hi).2)
  have ne : G.trianglesAt F.a ≠ G.trianglesAt F.b := fun h => F.ab (inj h)
  have hs := F.single
  have av := (G.symm F.a F.v).trans F.ear.1
  have bv := (G.symm F.b F.v).trans F.ear.2
  have ac := (G.symm F.a F.c).trans F.common.1
  have bc := (G.symm F.b F.c).trans F.common.2
  have cd := (G.symm F.c F.d).trans F.dc
  have ba := (G.symm F.b F.a).trans edge
  cases da : G.adj F.d F.a <;> cases db : G.adj F.d F.b <;>
    simp [pairCount,count,hit,one,G.loopless,edge,ba,av,bv,ac,bc,cd,vc,vd,
      G.symm F.a F.d,G.symm F.b F.d,da,db] at ha hb hs <;> omega

theorem after_four (a b z v t : Nat) (hz : z=0) (hv : v=1)
    (hr : (a=2 ∧ b=3) ∨ (a=3 ∧ b=2))
    (dz : t ≠ z) (da : t ≠ a) (db : t ≠ b) (dv : t ≠ v) : 4 ≤ t := by omega

theorem site_floor (G : Graph 13) (F : Roster G)
    (q : triangleValueCount G = 13)
    (leaf : G.degree F.z = 1) (ear : ∀ u, G.adj F.v u = true → u = F.a ∨ u = F.b)
    (off : ∀ i ∈ sites, G.adj (F.site i) F.a = false ∧ G.adj (F.site i) F.b = false)
    (i : Nat) (hi : i ∈ sites) : 4 ≤ G.trianglesAt (F.site i) := by
  obtain ⟨z,v,roots⟩ := four_low_ranks G F q leaf ear off
  have diff (x : V) (hx : F.site i ≠ x) : G.trianglesAt (F.site i) ≠ G.trianglesAt x :=
    fun h => hx (ranks_injective G q h)
  have dz := diff F.z (fun e => F.siteOff i hi (by simp [e]))
  have da := diff F.a (fun e => F.siteOff i hi (by simp [e]))
  have db := diff F.b (fun e => F.siteOff i hi (by simp [e]))
  have dv := diff F.v (by
    intro e
    have bad := (off i hi).1
    rw [e,F.ear.1] at bad
    exact Bool.noConfusion bad)
  exact after_four _ _ _ _ _ z v roots dz da db dv

#print axioms ranks_injective
#print axioms four_low_ranks
#print axioms site_floor
end Formal384b.K7PhysicalMiddle
