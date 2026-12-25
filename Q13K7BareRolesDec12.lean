module

public import Q13K7AstraNativeFloorFastDec12
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Produce the actual roster from a degree-one vertex, a two-neighbour
vertex and the seven sites missing both roots. In particular the contacts
of the last two remaining vertices are conclusions, not input data. -/
namespace Formal384b.K7Bare
open K7PhysicalRank K7PhysicalMiddle

def unguarded (G : Graph 13) (a b z v : V) :=
  (Finset.univ : Finset V).filter (fun u =>
    u ∉ ({a,b,z} : Finset V) ∧ u ≠ v ∧ G.adj u a = false ∧ G.adj u b = false)

/-- The contribution of the five remaining sites to one root's rank. -/
def rootRank (xa ya xb yb xy : Bool) :=
  1 + (one (xa && xb) + one (ya && yb)) + one (xa && ya && xy)

theorem splitRoles : ∀ xa ya xb yb xy : Bool,
    rootRank xa ya xb yb xy ≠ 1 →
    rootRank xb yb xa ya xy ≠ 1 →
    rootRank xa ya xb yb xy ≠ rootRank xb yb xa ya xy →
    xy = true ∧
      ((xa = true ∧ xb = true) ∧ (ya = true ∨ yb = true) ∨
       (ya = true ∧ yb = true) ∧ (xa = true ∨ xb = true)) := by decide

theorem five (G : Graph 13) (a b z v x y : V) (site : Nat → V)
    (perm : (List.finRange 13).Perm ([a,b,z,v,x,y] ++ sites.map site))
    (leaf : G.degree z = 1)
    (u : V) (miss : ∀ i ∈ sites, G.adj u (site i) = false) :
    G.trianglesAt u = pairCount (hit G u) [a,b,v,x,y] := by
  have p1 : [a,b,z,v,x,y].Perm [a,z,b,v,x,y] :=
    List.Perm.cons _ (List.Perm.swap _ _ _)
  have p2 : [a,z,b,v,x,y].Perm [z,a,b,v,x,y] := List.Perm.swap _ _ _
  have total := perm.trans ((p1.trans p2).append_right (sites.map site))
  rw [rank_in_actual_roster G u _ total]
  change pairCount (hit G u) (z :: ([a,b,v,x,y] ++ sites.map site)) = _
  rw [remove_silent _ z _ (fun t => silent_actual_leaf G z u t leaf)]
  apply trim_non_neighbors
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact miss i hi

theorem deriveRoles (G : Graph 13) (a b z v x y : V) (site : Nat → V)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1)
    (ab : a ≠ b) (vz : v ≠ z)
    (edges : G.adj v a = true ∧ G.adj v b = true)
    (ear : ∀ u, G.adj v u = true → u = a ∨ u = b)
    (off : ∀ i ∈ sites, G.adj (site i) a = false ∧ G.adj (site i) b = false)
    (disj : ∀ i ∈ sites, site i ∉ ({a,b,z} : Finset V))
    (hx : x ∉ ({a,b,z} : Finset V)) (hy : y ∉ ({a,b,z} : Finset V))
    (cover : ∀u:V, u∈({a,b,z}:Finset V) ∨ u=v ∨ u=x ∨ u=y ∨ ∃i∈sites,site i=u) :
    G.adj x y = true ∧
      ((G.adj x a = true ∧ G.adj x b = true) ∧ (G.adj y a = true ∨ G.adj y b = true) ∨
       (G.adj y a = true ∧ G.adj y b = true) ∧ (G.adj x a = true ∨ G.adj x b = true)) := by
  have perm := K7RosterPermutation.actual_roster_perm a b z v x y site cover
  have silence (u : V) (hu : u ∉ ({a,b,z} : Finset V)) : G.adj v u = false := by
    cases h : G.adj v u with
    | false => rfl
    | true =>
      rcases ear _ h with e | e <;> exact False.elim (hu (by simp [e]))
  have av := (G.symm _ _).trans edges.1
  have bv := (G.symm _ _).trans edges.2
  have vx := silence x hx
  have vy := silence y hy
  have veq : G.trianglesAt v = one (G.adj a b) := by
    have hv := five G a b z v x y site perm leaf v (fun i hi => silence _ (disj i hi))
    simpa [pairCount,count,hit,G.loopless,edges.1,edges.2,vx,vy,one] using hv
  have inj := ranks_injective G q
  have vpos : G.trianglesAt v ≠ 0 := fun h => vz (inj (h.trans (leaf_rank G z leaf).symm))
  have edge : G.adj a b = true := by
    cases h : G.adj a b with
    | true => rfl
    | false => exact False.elim (vpos (by simpa [h,one] using veq))
  have hv1 : G.trianglesAt v = 1 := by simpa [edge,one] using veq
  have ba := (G.symm _ _).trans edge
  have ha : G.trianglesAt a =
      rootRank (G.adj x a) (G.adj y a) (G.adj x b) (G.adj y b) (G.adj x y) := by
    have h := five G a b z v x y site perm leaf a (fun i hi => (G.symm _ _).trans (off i hi).1)
    simpa [pairCount,count,hit,one,rootRank,G.loopless,edge,av,bv,vx,vy,
      G.symm a x,G.symm b x,G.symm a y,G.symm b y,Nat.add_assoc] using h
  have hb : G.trianglesAt b =
      rootRank (G.adj x b) (G.adj y b) (G.adj x a) (G.adj y a) (G.adj x y) := by
    have h := five G a b z v x y site perm leaf b (fun i hi => (G.symm _ _).trans (off i hi).2)
    simpa [pairCount,count,hit,one,rootRank,G.loopless,ba,av,bv,vx,vy,
      G.symm a x,G.symm b x,G.symm a y,G.symm b y,Nat.add_assoc] using h
  have neq (u : V) (hu : G.adj v u = true) : u ≠ v := by
    intro e
    rw [e,G.loopless] at hu
    exact Bool.noConfusion hu
  exact splitRoles _ _ _ _ _
    (fun t => neq a edges.1 (inj (ha.trans (t.trans hv1.symm))))
    (fun t => neq b edges.2 (inj (hb.trans (t.trans hv1.symm))))
    (fun t => ab (inj (ha.trans (t.trans hb.symm))))

#print axioms splitRoles
#print axioms deriveRoles
end Formal384b.K7Bare
