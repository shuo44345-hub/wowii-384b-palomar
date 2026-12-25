module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace Formal384b.K7AtlasCover
abbrev I := Fin 7
abbrev Pair := I × I
def N (A : Rel I) (i : I) := (Finset.univ : Finset I).filter fun j => A i j=true
def E (A : Rel I) := (Finset.univ : Finset Pair).filter fun p =>
  p.1.val < p.2.val ∧ A p.1 p.2=true

theorem neighbors_iso {A B : Rel I} (p : Iso A B) (i : I) :
    (N A i).card=(N B (p.to i)).card := by
  classical
  apply Finset.card_bij (fun x _ => p.to x)
  · intro x hx
    simpa [N,← p.adj] using hx
  · intro x hx y hy h
    simpa only [p.left] using congrArg p.inv h
  · intro y hy
    refine ⟨p.inv y,?_,p.right y⟩
    simpa [N,p.adj,p.right] using hy

def norm (u v : I) : Pair := if u.val<v.val then (u,v) else (v,u)
def mapPair (f : I→I) (t : Pair) := norm (f t.1) (f t.2)
theorem undo_pair {A B : Rel I} (p : Iso A B) (t : Pair) (h : t.1.val<t.2.val) :
    mapPair p.inv (mapPair p.to t)=t := by
  rcases t with ⟨u,v⟩
  change u.val<v.val at h
  have rev : ¬v.val<u.val := by omega
  by_cases order : (p.to u).val < (p.to v).val
  · simp [mapPair,norm,order,p.left,h]
  · simp [mapPair,norm,order,p.left,rev]

theorem maps_edge {A B : Rel I} (p : Iso A B) (sb : ∀ x y, B x y=B y x)
    (t : Pair) (ht : t∈E A) : mapPair p.to t∈E B := by
  rcases t with ⟨u,v⟩
  obtain ⟨lt,edge⟩ : u.val<v.val ∧ A u v=true := by simpa [E] using ht
  have diff : p.to u ≠ p.to v := by
    intro h
    have h' : u=v := by simpa only [p.left] using congrArg p.inv h
    exact (Nat.ne_of_lt lt) (congrArg Fin.val h')
  have einf : B (p.to u) (p.to v)=true := by simpa only [←p.adj] using edge
  by_cases fwd : (p.to u).val < (p.to v).val
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [mapPair, norm, if_pos fwd]
      exact ⟨fwd,einf⟩⟩
  · have strict : (p.to v).val < (p.to u).val := by
      have d : (p.to u).val ≠ (p.to v).val := fun t => diff (Fin.ext t)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [mapPair, norm, if_neg fwd]
      exact ⟨strict,(sb _ _).trans einf⟩⟩

theorem edges_iso {A B : Rel I} (p : Iso A B) (sa : ∀ x y, A x y=A y x)
    (sb : ∀ x y, B x y=B y x) : (E A).card=(E B).card := by
  classical
  apply Finset.card_bij (fun t _ => mapPair p.to t)
  · exact maps_edge p sb
  · intro t ht u hu eq
    have h1 := ((Finset.mem_filter.mp ht).2).1
    have h2 := ((Finset.mem_filter.mp hu).2).1
    simpa only [undo_pair p t h1,undo_pair p u h2] using congrArg (mapPair p.inv) eq
  · intro u hu
    exact ⟨mapPair p.inv u,maps_edge p.symm sa u hu,undo_pair p.symm u ((Finset.mem_filter.mp hu).2).1⟩

#print axioms neighbors_iso
#print axioms edges_iso
theorem actualFiniteCount (p : I → Bool) :
    ((List.finRange 7).filter p).length = (Finset.univ.filter (fun i : I => p i=true)).card := by
  let L := (List.finRange 7).filter p
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange 7)
  have eq : L.toFinset = Finset.univ.filter (fun i : I => p i=true) := by
    ext i
    simp [L]
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)

theorem fiberCount (A : Rel I) (i : I) :
    ((E A).filter (fun t => t.1=i)).card =
    (Finset.univ.filter (fun j : I => i.val<j.val ∧ A i j=true)).card := by
  classical
  apply Finset.card_bij (fun p _ => p.2)
  · intro t ht
    obtain ⟨et,ft⟩ := Finset.mem_filter.mp ht
    have h := (Finset.mem_filter.mp et).2
    simpa [ft] using h
  · intro t ht u hu e
    exact Prod.ext ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm) e
  · intro j hj
    have prop := (Finset.mem_filter.mp hj).2
    exact ⟨(i,j),by simpa [E] using prop,rfl⟩

theorem listSum7 (f : I → Nat) : ((List.finRange 7).map f).sum=∑ i : I, f i := by
  have h : (List.finRange 7).toFinset = Finset.univ := by ext i; simp
  rw [← List.sum_toFinset f (List.nodup_finRange 7), h]

theorem programEdges_eq_E (A : Rel I) :
    (((List.finRange 7).map (fun i =>
      ((List.finRange 7).filter (fun j => decide (i.val<j.val) && A i j)).length)).sum)=(E A).card := by
  classical
  rw [listSum7]
  calc
    _ = ∑ i : I, ((E A).filter fun p => p.1=i).card := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [actualFiniteCount, fiberCount]
      simp
    _ = (E A).card := (Finset.card_eq_sum_card_fiberwise (s:=E A) (t:=Finset.univ)
      (f:=Prod.fst) (fun _ _ => Finset.mem_univ _)).symm

theorem passes_iso (n : Nat) (A B : Rel (Fin (n+1))) (sa : ∀ x y,A x y=A y x)
    (_loop : ∀ x,A x x=false) (p : Iso A B) (h : passes n A=true) : passes n B=true := by
  by_cases last : n=6
  · subst n
    have sb (x y : I) : B x y=B y x := by
      have s := sa (p.inv x) (p.inv y)
      simpa only [p.adj,p.right] using s
    have e0 := edges_iso p sa sb
    simp only [passes] at h ⊢
    change ((_ && _) && _) = true at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨⟨?_,?_⟩,List.all_eq_true.mpr ?_⟩
    · exact le_trans h.1.1 (((programEdges_eq_E A).trans (e0.trans (programEdges_eq_E B).symm)).le)
    · exact le_trans (((programEdges_eq_E A).trans (e0.trans (programEdges_eq_E B).symm)).ge) h.1.2
    · intro i hi
      have g := of_decide_eq_true ((List.all_eq_true.mp h.2) (p.inv i) (by simp))
      apply decide_eq_true
      have transport := neighbors_iso p (p.inv i)
      simp only [p.right] at transport
      change _=(N B i).card at transport
      rw [actualFiniteCount] at g ⊢
      change 2 ≤ (N A (p.inv i)).card at g
      change 2 ≤ (N B i).card
      exact transport ▸ g
  · simp [passes,last]
#print axioms programEdges_eq_E
#print axioms passes_iso
end Formal384b.K7AtlasCover
