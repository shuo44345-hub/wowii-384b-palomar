module

public import Formal384b.Definitions

@[expose] public section

namespace Formal384b.K7PhysicalRank
abbrev V := Fin 13
def one (b : Bool) : Nat := if b then 1 else 0
def count {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: l => one (p a) + count p l
def pairs {α : Type} : List α → List (α×α)
  | [] => []
  | a::t => (t.map fun b => (a,b)) ++ pairs t
def pairCount {α : Type} (B : α → α → Bool) : List α → Nat
  | [] => 0
  | a::t => count (B a) t + pairCount B t

theorem count_append {p : α→Bool} (l t : List α) :
    count p (l++t) = count p l + count p t := by
  induction l with
  | nil => simp [count]
  | cons a l ih => simp [count,ih,Nat.add_assoc]
theorem count_map (p : β→Bool) (f : α→β) (l : List α) :
    count p (l.map f) = count (fun i => p (f i)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [count,ih]
theorem pairCount_eq_pairs (B : α→α→Bool) (l : List α) :
    pairCount B l=count (fun p => B p.1 p.2) (pairs l) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [pairCount,pairs,count_append,count_map,ih]

def sortedProduct : List (V×V) :=
  (List.finRange 13).flatMap fun x =>
    ((List.finRange 13).filter (fun y => decide (x.val<y.val))).map fun y => (x,y)
theorem actual13sorted : pairs (List.finRange 13) = sortedProduct := by decide +kernel

def hit (G : Graph 13) (v x y : V) := G.adj v x && G.adj v y && G.adj x y
theorem hit_symm (G : Graph 13) (v x y : V) : hit G v x y = hit G v y x := by
  unfold hit
  rw [G.symm x y]
  rw [Bool.and_comm (G.adj v x) (G.adj v y)]

theorem true_filtered_row (G : Graph 13) (v x : V) (l : List V) :
    (l.filter (fun y => decide (x.val<y.val) && G.adj v x && G.adj v y && G.adj x y)).length =
    count (hit G v x) (l.filter (fun y => decide (x.val<y.val))) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    cases a : decide (x.val<y.val) <;> cases b : G.adj v x <;>
      cases c : G.adj v y <;> cases d : G.adj x y <;>
      simp [List.filter,a,b,c,d,count,one,hit] at ih ⊢ <;> omega

theorem true_product (G : Graph 13) (v : V) (xs ys : List V) :
    (xs.flatMap (fun x => ys.filter (fun y => decide (x.val<y.val) &&
      G.adj v x && G.adj v y && G.adj x y))).length =
    count (fun p : V×V => hit G v p.1 p.2) (xs.flatMap (fun x =>
      (ys.filter fun y => decide (x.val<y.val)).map fun y => (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,count_append,count_map,true_filtered_row,ih]

theorem native_rank_as_pairs (G : Graph 13) (v : V) :
    G.trianglesAt v = pairCount (hit G v) (List.finRange 13) := by
  rw [pairCount_eq_pairs,actual13sorted]
  exact true_product G v _ _

theorem count_perm (p : α→Bool) {s t : List α} (h : s.Perm t) :
    count p s=count p t := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [count,ih]
  | swap x y t => simp only [count]; omega
  | trans p q ih1 ih2 => exact ih1.trans ih2
theorem pairCount_perm (B : α→α→Bool) (sym : ∀ x y, B x y=B y x)
    {s t : List α} (h : s.Perm t) : pairCount B s=pairCount B t := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [pairCount,count_perm _ h,ih]
  | swap x y t => simp only [pairCount,count,sym x y]; omega
  | trans p q ih1 ih2 => exact ih1.trans ih2
theorem rank_in_actual_roster (G : Graph 13) (v : V) (L : List V)
    (allLabels : (List.finRange 13).Perm L) :
    G.trianglesAt v=pairCount (hit G v) L :=
  (native_rank_as_pairs G v).trans (pairCount_perm _ (hit_symm G v) allLabels)


theorem pairCount_map (B : β→β→Bool) (f : α→β) (xs : List α) :
    pairCount B (xs.map f)=pairCount (fun x y => B (f x) (f y)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,pairCount,count_map,ih]
theorem count_zero (p : α→Bool) (xs : List α) (silent : ∀ x,p x=false) :
    count p xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [count,one,silent,ih]
theorem remove_silent (B : α→α→Bool) (v : α) (xs : List α)
    (silent : ∀ x,B v x=false) : pairCount B (v::xs)=pairCount B xs := by
  simp only [pairCount,count_zero _ _ silent,Nat.zero_add]

theorem unique_of_length_one {α : Type} {l : List α} (h : l.length=1)
    {u v : α} (hu : u∈l) (hv : v∈l) : u=v := by
  cases l with
  | nil => simp at h
  | cons x l =>
    cases l with
    | nil =>
      have ux : u=x := by simpa using hu
      have vx : v=x := by simpa using hv
      exact ux.trans vx.symm
    | cons y ys => simp at h

theorem silent_actual_leaf (G : Graph 13) (z r x : V) (leaf : G.degree z=1) :
    hit G r z x=false := by
  cases a : G.adj r z with
  | false => simp [hit,a]
  | true =>
    cases b : G.adj z x with
    | false => simp [hit,b]
    | true =>
      have rev : G.adj z r=true := (G.symm _ _).trans a
      have eq : r=x := unique_of_length_one (l := (List.finRange 13).filter (G.adj z)) leaf
        (by simp [rev]) (by simp [b])
      subst x
      simp [hit,G.loopless]

def sites : List Nat := [0,1,2,3,4,5,6]
def checkedPairs : List (Nat×Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
theorem seven_pairs : pairs sites=checkedPairs := by decide +kernel
def rankFormula (A : Nat→Nat→Bool) (C D : Nat→Bool) (i : Nat) : Nat :=
  count (fun p => A i p.1 && A i p.2 && A p.1 p.2) checkedPairs +
  count (fun j => C i && C j && A i j) sites +
  count (fun j => D i && D j && A i j) sites + one (C i && D i)

/-- No formula for the original triangle count is assumed. The sole
hypotheses are the true roster order up to permutation, actual rootless
adjacencies and ear/leaf facts, and the actual c-d edge. -/
theorem actual_rank_formula (G : Graph 13) (a b z v c d : V) (site : Nat→V)
    (roster : (List.finRange 13).Perm ([a,b,z,v,c,d] ++ sites.map site))
    (leaf : G.degree z=1) (ear : ∀ x, G.adj v x=true → x=a ∨ x=b)
    (cd : G.adj c d=true) (i : Nat)
    (ra : G.adj (site i) a=false) (rb : G.adj (site i) b=false)
    (na : site i≠a) (nb : site i≠b) :
    G.trianglesAt (site i) =
      rankFormula (fun x y => G.adj (site x) (site y))
        (fun x => G.adj c (site x)) (fun x => G.adj d (site x)) i := by
  have rv : G.adj (site i) v=false := by
    cases h : G.adj (site i) v with
    | false => rfl
    | true => exact False.elim ((ear _ ((G.symm _ _).trans h)).elim na nb)
  have special (w : V) (off : G.adj (site i) w=false) (x : V) :
      hit G (site i) w x=false := by simp [hit,off]
  rw [rank_in_actual_roster G _ _ roster]
  change pairCount (hit G (site i)) (a::b::z::v::c::d::sites.map site)=_
  rw [remove_silent _ a _ (special a ra),remove_silent _ b _ (special b rb),
    remove_silent _ z _ (silent_actual_leaf G z (site i) · leaf),
    remove_silent _ v _ (special v rv)]
  simp only [pairCount,count,count_map,pairCount_map]
  rw [pairCount_eq_pairs,seven_pairs]
  simp only [hit,rankFormula,cd,Bool.and_true,G.symm (site i) c,G.symm (site i) d]
  simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  omega


theorem count_congr_on {α : Type} (f g : α→Bool) (l : List α)
    (same : ∀x∈l,f x=g x) : count f l=count g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [count,same x (by simp),ih (fun y hy => same y (by simp [hy]))]
theorem rankFormula_agrees (A B : Nat→Nat→Bool) (c d C D : Nat→Bool) (i : Nat)
    (hi : i∈sites) (adj : ∀j∈sites,∀k∈sites,A j k=B j k)
    (cm : ∀j∈sites,c j=C j) (dm : ∀j∈sites,d j=D j) :
    rankFormula A c d i=rankFormula B C D i := by
  have tab : checkedPairs.all (fun p => decide (p.1∈sites ∧ p.2∈sites))=true := by decide
  have base : count (fun p => A i p.1 && A i p.2 && A p.1 p.2) checkedPairs =
      count (fun p => B i p.1 && B i p.2 && B p.1 p.2) checkedPairs := by
    apply count_congr_on
    intro p hp
    obtain ⟨hx,hy⟩ := of_decide_eq_true ((List.all_eq_true.mp tab) p hp)
    simp only [adj i hi p.1 hx,adj i hi p.2 hy,adj p.1 hx p.2 hy]
  have arm (h H : Nat→Bool) (matchH : ∀j∈sites,h j=H j) :
      count (fun j => h i && h j && A i j) sites =
      count (fun j => H i && H j && B i j) sites := by
    apply count_congr_on
    intro j hj
    simp only [matchH i hi,matchH j hj,adj i hi j hj]
  unfold rankFormula
  rw [base,arm c C cm,arm d D dm,cm i hi,dm i hi]

abbrev M := Fin 128
def maskBit (h : M) (k : Nat) := h.val.testBit k
def packedEdge (A : List M) (j k : Nat) := maskBit (A[j]?.getD 0) k
/-- The packed row equation from the original 13-vertex trianglesAt value.
Every bit-projection hypothesis is a literal original adjacency equality;
the independently checked nine-mask lemma constructs them in finite indices. -/
theorem native_original_as_packed (G : Graph 13) (a b z v c d : V) (site : Nat→V)
    (roster : (List.finRange 13).Perm ([a,b,z,v,c,d] ++ sites.map site))
    (leaf : G.degree z=1) (ear : ∀x,G.adj v x=true → x=a ∨ x=b)
    (cd : G.adj c d=true) (i : Nat) (hi : i∈sites)
    (ra : G.adj (site i) a=false) (rb : G.adj (site i) b=false)
    (na : site i≠a) (nb : site i≠b)
    (A : List M) (C D : M)
    (row : ∀ j∈sites, ∀k∈sites,G.adj (site j) (site k)=packedEdge A j k)
    (cm : ∀j∈sites,G.adj c (site j)=maskBit C j)
    (dm : ∀j∈sites,G.adj d (site j)=maskBit D j) :
    G.trianglesAt (site i)=rankFormula (packedEdge A) (maskBit C) (maskBit D) i :=
  (actual_rank_formula G a b z v c d site roster leaf ear cd i ra rb na nb).trans
    (rankFormula_agrees _ _ _ _ _ _ i hi row cm dm)
#print axioms native_original_as_packed
end Formal384b.K7PhysicalRank
