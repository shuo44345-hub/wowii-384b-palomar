module

public import Q13K7AstraOnlyDegreesDec12
public import Q15RootRanksAstraV2Dec12

@[expose] public section

/-! The ear and partition are derived from the labelled 13-vertex graph.
Only the two roots pay for a contact. A leaf edge is allowed anywhere.
No assumption about the number of remote sites enters the construction. -/
namespace Formal384b.Q13Boundary
open K7PhysicalRank (V count_zero native_rank_as_pairs pairCount_eq_pairs hit silent_actual_leaf)
open K7PhysicalMiddle (ranks_injective leaf_rank)
open K7IntrinsicAstra (remote select_pair no_leaf_root equals_unguarded)
open Q15Root (Ear)
open H11Rank (nbr edgeCount actualLinkEdges)
set_option maxHeartbeats 250000

theorem locate (G : Graph 13) (z v : V) (q : triangleValueCount G = 13)
    (leaf : G.degree z = 1) (deg : G.degree v = 2) :
    ∃ E : Ear G, E.z = z ∧ E.t = v ∧ G.trianglesAt E.b < G.trianglesAt E.a := by
  obtain ⟨a,b,ab,edges,ear⟩ := select_pair G v deg
  have vz : v ≠ z := by
    intro h
    rw [h,leaf] at deg
    exact (by decide : (1:Nat) ≠ 2) deg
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
  have edge : G.adj a b = true := by
    cases h : G.adj a b with
    | true => rfl
    | false =>
      exfalso
      apply vz
      apply ranks_injective G q
      rw [leaf_rank G z leaf,native_rank_as_pairs,pairCount_eq_pairs]
      apply count_zero
      rintro ⟨x,y⟩
      change hit G v x y = false
      cases hx : G.adj v x with
      | false => simp [hit,hx]
      | true =>
        cases hy : G.adj v y with
        | false => simp [hit,hy]
        | true =>
          rcases ear x hx with xa | xb <;> rcases ear y hy with ya | yb <;>
            subst x <;> subst y <;> simp [hit,G.loopless,h,G.symm b a]
  have av := (G.symm _ _).trans edges.1
  have bv := (G.symm _ _).trans edges.2
  have ne : G.trianglesAt a ≠ G.trianglesAt b := fun eq => ab (ranks_injective G q eq)
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨⟨b,a,v,z,(G.symm _ _).trans edge,bv,av,bz,az,vz,leaf,deg,
        fun u hu => (ear u hu).symm⟩,rfl,rfl,h⟩
  · exact ⟨⟨a,b,v,z,edge,av,bv,az,bz,vz,leaf,deg,ear⟩,rfl,rfl,h⟩

variable {G : Graph 13}

def A (E : Ear G) := nbr G E.free E.a
def B (E : Ear G) := nbr G E.free E.b
def P (E : Ear G) := A E ∪ B E
def R (E : Ear G) := E.free \ P E

theorem free_mem (E : Ear G) (x : V) :
    x ∈ E.free ↔ x ≠ E.a ∧ x ≠ E.b ∧ x ≠ E.t ∧ x ≠ E.z := by
  simp [Ear.free,not_or]

theorem P_sub (E : Ear G) : P E ⊆ E.free := by
  intro x hx
  rcases Finset.mem_union.mp hx with ha | hb
  · exact (Finset.mem_filter.mp ha).1
  · exact (Finset.mem_filter.mp hb).1

theorem R_mem (E : Ear G) (x : V) :
    x ∈ R E ↔ x ∈ E.free ∧ G.adj x E.a = false ∧ G.adj x E.b = false := by
  by_cases hx : x ∈ E.free <;>
    simp [R,P,A,B,nbr,hx,G.symm E.a x,G.symm E.b x,not_or]

theorem R_eq (E : Ear G) : R E = remote G E.z E.t := by
  rw [equals_unguarded G E.z E.t E.a E.b
    ⟨(G.symm _ _).trans E.atip,(G.symm _ _).trans E.btip⟩ E.tip]
  ext x
  rw [R_mem,free_mem]
  simp [K7Bare.unguarded,not_or,and_assoc,and_left_comm,and_comm]

theorem ranks (E : Ear G) :
    G.trianglesAt E.a = 1 + (A E ∩ B E).card + edgeCount G (A E) ∧
    G.trianglesAt E.b = 1 + (A E ∩ B E).card + edgeCount G (B E) := by
  have ha : nbr G E.paid E.a = A E := by
    ext x
    cases h : G.adj E.a x <;> simp [A,nbr,Ear.paid,h]
  have hb : nbr G E.paid E.b = B E := by
    ext x
    cases h : G.adj E.b x <;> simp [B,nbr,Ear.paid,h]
  obtain ⟨ra,rb⟩ := E.rootRanks
  rw [ha,hb] at ra rb
  rw [Finset.inter_comm] at rb
  exact ⟨ra,rb⟩

/-- For all nine free vertices, z and t contribute zero, even if z touches x. -/
theorem true_link (E : Ear G) (x : V) (hx : x ∈ E.free) :
    G.trianglesAt x = edgeCount G (nbr G (insert E.a (insert E.b E.free)) x) := by
  obtain ⟨xa,xb,_,_⟩ := (free_mem E x).mp hx
  apply actualLinkEdges G _ x (by simp [hx])
  intro y w xy xw yw
  have yt : y ≠ E.t := by
    intro e
    rw [e] at xy
    exact (E.tip x ((G.symm _ _).trans xy)).elim xa xb
  have yz : y ≠ E.z := by
    intro e
    rw [e] at xy yw
    have no := silent_actual_leaf G E.z x w E.leaf
    simp [hit,xy,xw,yw] at no
  by_cases ya : y = E.a
  · simp [ya]
  by_cases yb : y = E.b
  · simp [yb]
  have mem := (free_mem E y).mpr ⟨ya,yb,yt,yz⟩
  simp [mem]

theorem site_rank (E : Ear G) (x : V) (hx : x ∈ R E) :
    G.trianglesAt x = edgeCount G (nbr G E.free x) := by
  obtain ⟨mem,xa,xb⟩ := (R_mem E x).mp hx
  rw [true_link E x mem]
  simp [nbr,Finset.filter_insert,xa,xb]

private theorem low_one (t : Nat) (h : t ≤ 1) (ne : t ≠ 0) : t = 1 := by omega
private theorem high_two (t : Nat) (h : t ≠ 0) (ne : t ≠ 1) : 2 ≤ t := by omega

theorem free_floor (E : Ear G) (q : triangleValueCount G = 13) :
    ∀ x ∈ E.free, 2 ≤ G.trianglesAt x := by
  have inj := ranks_injective G q
  have tz := leaf_rank G E.z E.leaf
  have tt : G.trianglesAt E.t = 1 := low_one _
    (G.trianglesAt_le_one_of_degree_le_two E.t (Nat.le_of_eq E.two))
    (fun h => E.tz (inj (h.trans tz.symm)))
  intro x hx
  obtain ⟨_,_,xt,xz⟩ := (free_mem E x).mp hx
  exact high_two _ (fun h => xz (inj (h.trans tz.symm))) (fun h => xt (inj (h.trans tt.symm)))

structure Boundary (E : Ear G) (k : Nat) : Prop where
  remoteSize : (R E).card = k
  contactSize : (P E).card = 9 - k
  sites : Nonempty (Fin k ≃ ↥(R E))
  contacts : Nonempty (Fin (9-k) ≃ ↥(P E))
  ordered : G.trianglesAt E.b < G.trianglesAt E.a
  lower : 2 ≤ G.trianglesAt E.b
  distinct : Function.Injective G.trianglesAt
  floor : ∀ x ∈ E.free, 2 ≤ G.trianglesAt x

theorem physical (G : Graph 13) (z v : V) (q : triangleValueCount G = 13)
    (leaf : G.degree z = 1) (deg : G.degree v = 2)
    (k : Nat) (size : (remote G z v).card = k) :
    ∃ E : Ear G, E.z = z ∧ E.t = v ∧ Boundary E k := by
  classical
  obtain ⟨E,ez,et,ord⟩ := locate G z v q leaf deg
  have rs : (R E).card = k := by rw [R_eq,ez,et,size]
  have ps : (P E).card = 9 - k := by
    have nine : E.free.card = 9 := E.freeCard
    have sub := Finset.card_le_card (P_sub E)
    have rel := rs
    rw [R,Finset.card_sdiff_of_subset (P_sub E)] at rel
    omega
  exact ⟨E,ez,et,rs,ps,⟨(Finset.equivFinOfCardEq rs).symm⟩,
    ⟨(Finset.equivFinOfCardEq ps).symm⟩,ord,(E.rootFloor q).2.1,ranks_injective G q,
    free_floor E q⟩

#print axioms physical
#print axioms site_rank
#print axioms ranks
end Formal384b.Q13Boundary
