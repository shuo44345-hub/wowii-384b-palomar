module

public import H11RankSupportDec12
public import H12OriginalCommonSix

@[expose] public section

/- An actual relabeling of an induced graph does not in general preserve
   the order of the two endpoints of a triangle. We first count BOTH
   orientations, transport both indices by the embedding, and divide by 2. -/
namespace Formal384b.H12RealRank
open H11Rank (induced)
open H12Profile1026Emitter (V)
open H12TrueFin11TriangleRank (nativeRank)
open H12RoleSort (actual Color counts)

variable {n m : Nat}

def tri (G : Graph n) (t x y : Fin n) : Nat :=
  if G.adj t x = true ∧ G.adj t y = true ∧ G.adj x y = true then 1 else 0

private def ordered (G : Graph n) (t x y : Fin n) : Nat :=
  if x.val < y.val ∧ G.adj t x = true ∧ G.adj t y = true ∧ G.adj x y = true then 1 else 0

private theorem flatten (f : Fin n → List (Fin n)) (l : List (Fin n)) (nd : l.Nodup) :
    (l.flatMap f).length = ∑ x ∈ l.toFinset, (f x).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    have off : a ∉ l.toFinset := fun h => ne (List.mem_toFinset.mp h)
    rw [List.flatMap_cons,List.length_append,List.toFinset_cons,Finset.sum_insert off,ih d]

private theorem asSum (G : Graph n) (t : Fin n) :
    G.trianglesAt t = ∑ x, ∑ y, ordered G t x y := by
  let test := fun x y : Fin n => decide (x.val < y.val) && G.adj t x && G.adj t y && G.adj x y
  let f := fun x => (List.finRange n).filter (test x)
  have u : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  change ((List.finRange n).flatMap f).length = _
  rw [flatten f _ (List.nodup_finRange n),u]
  apply Finset.sum_congr rfl
  intro x _
  have d : (f x).Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have e : (f x).toFinset = Finset.univ.filter (fun y => test x y = true) := by
    ext y
    simp [f]
  rw [← List.toFinset_card_of_nodup d,e,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro y _
  simp [test,ordered,and_assoc]

theorem directed (G : Graph n) (t : Fin n) :
    2 * G.trianglesAt t = ∑ x, ∑ y, tri G t x y := by
  have split (x y : Fin n) : tri G t x y = ordered G t x y + ordered G t y x := by
    by_cases xy : x.val < y.val
    · have yx : ¬ y.val < x.val := by omega
      simp [tri,ordered,xy,yx]
    by_cases yx : y.val < x.val
    · simp [tri,ordered,xy,yx,G.symm y x,and_left_comm]
    have eq : x = y := Fin.ext (by omega)
    subst y
    simp [tri,ordered,G.loopless]
  simp only [split,Finset.sum_add_distrib,asSum]
  have rev : (∑ x, ∑ y, ordered G t y x) = ∑ x, ∑ y, ordered G t x y :=
    Finset.sum_comm
  rw [rev]
  omega

def relabel (G : Graph n) (r : Fin m ↪ Fin n) : Graph m where
  adj x y := G.adj (r x) (r y)
  symm x y := G.symm _ _
  loopless x := G.loopless _

private theorem sumOver (A : Finset (Fin n)) (r : Fin m ↪ Fin n)
    (all : ∀ x, x ∈ A ↔ ∃ i, r i = x) (f : Fin n → Nat) :
    (∑ x, f (r x)) = ∑ y ∈ A, f y := by
  apply Finset.sum_bij (fun i _ => r i)
  · exact fun i _ => (all _).mpr ⟨i,rfl⟩
  · exact fun _ _ _ _ h => r.injective h
  · intro x hx
    obtain ⟨i,rfl⟩ := (all x).mp hx
    exact ⟨i,Finset.mem_univ _,rfl⟩
  · exact fun _ _ => rfl

theorem rankTransfer (G : Graph n) (A : Finset (Fin n)) (r : Fin m ↪ Fin n)
    (all : ∀ x, x ∈ A ↔ ∃ i, r i = x) (t : Fin m) :
    (relabel G r).trianglesAt t = (induced G A).trianglesAt (r t) := by
  have rt : r t ∈ A := (all _).mpr ⟨t,rfl⟩
  have small : 2 * (relabel G r).trianglesAt t =
      ∑ x ∈ A, ∑ y ∈ A, tri G (r t) x y := by
    rw [directed,← sumOver A r all (fun x => ∑ y ∈ A, tri G (r t) x y)]
    apply Finset.sum_congr rfl
    intro i _
    exact sumOver A r all (tri G (r t) (r i))
  have big : 2 * (induced G A).trianglesAt (r t) =
      ∑ x ∈ A, ∑ y ∈ A, tri G (r t) x y := by
    rw [directed]
    have out (x : Fin n) (hx : x ∉ A) : (∑ y, tri (induced G A) (r t) x y) = 0 := by
      simp [tri,induced,hx]
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => out x hx)]
    apply Finset.sum_congr rfl
    intro x hx
    have outside (y : Fin n) (hy : y ∉ A) : tri (induced G A) (r t) x y = 0 := by
      simp [tri,induced,hy]
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun y _ hy => outside y hy)]
    apply Finset.sum_congr rfl
    intro y hy
    simp [tri,induced,hx,hy,rt]
  omega

def category (G : Graph n) (a b x : Fin n) : Color :=
  if x = a then 0 else if x = b then 1 else
  if G.adj a x then (if G.adj b x then 4 else 2) else (if G.adj b x then 3 else 5)

theorem censusTransfer (G : Graph n) (A : Finset (Fin n)) (r : V ↪ Fin n)
    (all : ∀ x, x ∈ A ↔ ∃ i, r i = x) (j : Color) :
    counts (actual (relabel G r).adj) j =
      (A.filter (fun x => category G (r 0) (r 1) x = j)).card := by
  have eq : actual (relabel G r).adj = fun i => category G (r 0) (r 1) (r i) := by
    funext x
    by_cases x0 : x = 0
    · subst x; simp [actual,H12RoleSort.role,relabel,category]
    by_cases x1 : x = 1
    · subst x; simp [actual,H12RoleSort.role,relabel,category]
    have n0 : r x ≠ r 0 := fun h => x0 (r.injective h)
    have n1 : r x ≠ r 1 := fun h => x1 (r.injective h)
    cases a : G.adj (r 0) (r x) <;> cases b : G.adj (r 1) (r x) <;>
      simp only [actual,H12RoleSort.role,relabel,category,if_neg x0,if_neg x1,
        if_neg n0,if_neg n1,a,b] <;> rfl
  rw [eq]
  unfold counts
  rw [Fintype.card_subtype]
  exact H12OriginalCommonSix.countTransfer A r all (fun x => category G (r 0) (r 1) x = j)

#print axioms Formal384b.H12RealRank.rankTransfer
#print axioms Formal384b.H12RealRank.censusTransfer
end Formal384b.H12RealRank
