module

public import Q13BoundaryOriginalDec12

@[expose] public section

/-! The uncolored free graph only knows its nine vertices and the set of
remote vertices. No contact colors or hypotheses about the leaf's neighbor
are supplied to the finite problem. -/
namespace Formal384b.Q13Nine
open Q15Root (Ear)
open Q13Boundary (R P A B free_mem R_mem free_floor true_link site_rank)
open K7PhysicalRank (V)
open K7PhysicalMiddle (ranks_injective)
open H11Rank (nbr edgeCount degreeOn edgeInsert rankCapacity)
open H11SinglePendant (edgeNe)
set_option maxHeartbeats 240000

def r (G : Graph 13) (F : Finset V) (x : V) : Nat := edgeCount G (nbr G F x)
def d (G : Graph 13) (F U : Finset V) (x : V) : Nat := degreeOn G (F \ U) x
def top (G : Graph 13) (F U : Finset V) (x : V) : Nat :=
  if x ∈ U then r G F x else r G F x + 2*d G F U x + 1
def demand (G : Graph 13) (F U : Finset V) (x : V) : Nat :=
  if x ∈ U then 2 else if degreeOn G F x ≤ 1 then 0 else 1

variable {G : Graph 13}

theorem remote_exact (E : Ear G) (x : V) (xu : x ∈ R E) :
    G.trianglesAt x = r G E.free x := site_rank E x xu

/-- A contribution through either root uses a genuine non-remote neighbor. -/
theorem arm (E : Ear G) (x : V) (s : V) (side : s = E.a ∨ s = E.b) :
    degreeOn G (nbr G E.free x) s ≤ d G E.free (R E) x := by
  unfold d degreeOn
  apply Finset.card_le_card
  intro y hy
  obtain ⟨yn,sy⟩ := Finset.mem_filter.mp hy
  obtain ⟨yf,xy⟩ := Finset.mem_filter.mp yn
  have yu : y ∉ R E := by
    intro inR
    obtain ⟨_,ya,yb⟩ := (R_mem E y).mp inR
    have ys := (G.symm _ _).trans sy
    rcases side with a | b
    · rw [a,ya] at ys; exact Bool.noConfusion ys
    · rw [b,yb] at ys; exact Bool.noConfusion ys
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨yf,yu⟩,xy⟩

theorem split_rank (E : Ear G) (x : V) (xf : x ∈ E.free) :
    G.trianglesAt x =
      if G.adj x E.a = true then
        if G.adj x E.b = true then r G E.free x + degreeOn G (nbr G E.free x) E.b +
          (degreeOn G (nbr G E.free x) E.a + 1)
        else r G E.free x + degreeOn G (nbr G E.free x) E.a
      else if G.adj x E.b = true then r G E.free x + degreeOn G (nbr G E.free x) E.b
      else r G E.free x := by
  let W := nbr G E.free x
  have ao : E.a ∉ W := by simp [W,nbr,Ear.free]
  have bo : E.b ∉ W := by simp [W,nbr,Ear.free]
  have ao' : E.a ∉ insert E.b W := by simp [edgeNe G E.ab,ao]
  have extra : degreeOn G (insert E.b W) E.a = degreeOn G W E.a + 1 := by
    have off : E.b ∉ W.filter (fun y => G.adj E.a y = true) :=
      fun h => bo (Finset.mem_filter.mp h).1
    unfold degreeOn
    rw [Finset.filter_insert,if_pos E.ab,Finset.card_insert_of_notMem off]
  have link : nbr G (insert E.a (insert E.b E.free)) x =
      if G.adj x E.a = true then
        insert E.a (if G.adj x E.b = true then insert E.b W else W)
      else if G.adj x E.b = true then insert E.b W else W := by
    simp only [W,nbr,Finset.filter_insert]
  rw [true_link E x xf,link]
  cases ha : G.adj x E.a <;> cases hb : G.adj x E.b <;>
    simp only [Bool.false_eq_true,if_false,if_true,edgeInsert G (insert E.b W) E.a ao',
      edgeInsert G W E.a ao,edgeInsert G W E.b bo,extra] <;> rfl

theorem upper_bound (E : Ear G) (x : V) (xf : x ∈ E.free) :
    G.trianglesAt x ≤ r G E.free x + 2*d G E.free (R E) x + 1 := by
  have a := arm E x E.a (Or.inl rfl)
  have b := arm E x E.b (Or.inr rfl)
  rw [split_rank E x xf]
  split <;> split <;> omega

theorem single_bound (E : Ear G) (x : V) (xf : x ∈ E.free)
    (one : ¬(G.adj x E.a = true ∧ G.adj x E.b = true)) :
    G.trianglesAt x ≤ r G E.free x + d G E.free (R E) x := by
  have a := arm E x E.a (Or.inl rfl)
  have b := arm E x E.b (Or.inr rfl)
  rw [split_rank E x xf]
  split <;> split
  · rename_i ha hb; exact False.elim (one ⟨ha,hb⟩)
  · omega
  · omega
  · omega

theorem top_bound (E : Ear G) (x : V) (xf : x ∈ E.free) :
    G.trianglesAt x ≤ top G E.free (R E) x := by
  unfold top
  split
  · rename_i xu; exact (remote_exact E x xu).le
  · exact upper_bound E x xf

theorem forced (E : Ear G) (q : triangleValueCount G = 13) (x : V) (xf : x ∈ E.free)
    (low : r G E.free x + d G E.free (R E) x < 2) :
    G.adj x E.a = true ∧ G.adj x E.b = true := by
  by_contra miss
  exact (not_le_of_gt low) (le_trans (free_floor E q x xf) (single_bound E x xf miss))

theorem top_capacity (E : Ear G) (q : triangleValueCount G = 13) (k : Nat) :
    (E.free.filter (fun x => top G E.free (R E) x ≤ k+1)).card ≤ k := by
  apply rankCapacity G E.free _ k
    (fun _ _ _ _ eq => ranks_injective G q eq) (free_floor E q) (Finset.filter_subset _ _)
  intro x hx
  obtain ⟨xf,h⟩ := Finset.mem_filter.mp hx
  exact le_trans (top_bound E x xf) h

#print axioms remote_exact
#print axioms upper_bound
#print axioms single_bound
#print axioms forced
#print axioms top_capacity
end Formal384b.Q13Nine
