module

public import Formal384b.UpstreamAdapter

@[expose] public section

/-! A finite labelling of the actual upstream graph, preserving
connectivity, omitted vertices, and the complete oriented pair count.
This module does not import the upstream problem statement. -/
namespace Formal384b.Upstream
universe u
variable {α : Type u} {n : ℕ}
variable (G : SimpleGraph α) [DecidableRel G.Adj] (e : Fin n ≃ α)

def label : Graph n where
  adj i j := decide (G.Adj (e i) (e j))
  symm i j := by simp [G.adj_comm (e i) (e j)]
  loopless i := by simp

@[simp] theorem label_adj (i j : Fin n) :
    (label G e).adj i j = true ↔ G.Adj (e i) (e j) := by
  simp [label]

theorem label_connected (con : G.Connected) : Formal384b.Connected (label G e) := by
  have lift (x y : α) (h : Relation.ReflTransGen G.Adj x y) :
      Reach (label G e) (e.symm x) (e.symm y) := by
    induction h with
    | refl => exact Reach.refl _
    | tail _ edge ih => exact Reach.step ih (by simpa using edge)
  intro i j
  simpa using lift (e i) (e j) ((G.reachable_iff_reflTransGen _ _).mp (con _ _))

theorem label_omit (S : VertexSet n) (ok : Formal384b.Omittable (label G e) S) :
    ∃ U : Finset α, Omittable G U ∧ U.card = cardinal S := by
  let W := (List.finRange n).filter S
  let U := W.toFinset.map e.toEmbedding
  have mem (x : Fin n) : e x ∈ U ↔ S x = true := by
    simp [U,W]
  refine ⟨U,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,k,ne,ij,ik,sj,sk⟩ := ok i ((mem i).mp hx)
    exact ⟨e j,e k,e.injective.ne ne,(label_adj G e i j).mp ij,
      (label_adj G e i k).mp ik,by simp [mem,sj],by simp [mem,sk]⟩
  · have nd : W.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
    exact (Finset.card_map e.toEmbedding).trans (List.toFinset_card_of_nodup nd)

def linkPairs (i : Fin n) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p =>
    p.1.val < p.2.val ∧ G.Adj (e i) (e p.1) ∧ G.Adj (e i) (e p.2) ∧ G.Adj (e p.1) (e p.2))

theorem pair_mem (i j k : Fin n) :
    (j,k) ∈ linkPairs G e i ↔ j.val < k.val ∧
      G.Adj (e i) (e j) ∧ G.Adj (e i) (e k) ∧ G.Adj (e j) (e k) := by
  simp [linkPairs]

theorem label_pairs (i : Fin n) : (label G e).trianglesAt i = (linkPairs G e i).card := by
  let L := List.finRange n
  have nd : L.Nodup := List.nodup_finRange n
  have all : L.toFinset = Finset.univ := by ext j; simp [L]
  let H := label G e
  let R (j : Fin n) := L.filter (fun k =>
    decide (j.val < k.val) && H.adj i j && H.adj i k && H.adj j k)
  change (L.flatMap R).length = _
  rw [List.length_flatMap,← List.sum_toFinset (fun a => (R a).length) nd,all]
  unfold linkPairs
  rw [Finset.card_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  have row : (R j).toFinset = Finset.univ.filter (fun k : Fin n =>
      j.val < k.val ∧ G.Adj (e i) (e j) ∧ G.Adj (e i) (e k) ∧ G.Adj (e j) (e k)) := by
    ext k
    simp [R,H,L,and_assoc]
  have nr : (R j).Nodup := List.filter_sublist.nodup nd
  rw [← List.toFinset_card_of_nodup nr,row,Finset.card_filter]

#print axioms label_connected
#print axioms label_omit
#print axioms label_pairs
end Formal384b.Upstream
