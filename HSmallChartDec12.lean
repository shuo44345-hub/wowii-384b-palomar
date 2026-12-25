module

public import HSmallSoundDec12
public import Q13K7IntegratedAtlasAstraDec12

@[expose] public section
namespace Formal384b.OddBonus
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H11Rank (degreeOn)
open K7AtlasCover (rawEdge maskRel Rel)
open K7Integrated (Covered)
open Q13Nine (choice_of_labels Corr pull rank_transfer)
open OddTest (Matrix Guard ranks Enough)
variable {n h : Nat} {G : Graph n} {A : Matrix}
set_option maxHeartbeats 230000

structure Chart (G : Graph n) (h : Nat) (A : Matrix) where
  atV : Nat → Fin n
  size : G.highCount = h
  inside : ∀ i < h, atV i ∈ actualHigh G
  onto : ∀ x ∈ actualHigh G, ∃ i < h, atV i = x
  inject : ∀ i < h, ∀ j < h, atV i = atV j → i = j
  edges : ∀ i < h, ∀ j < h, G.adj (atV i) (atV j) = A i j
  ranked : ∀ i < h, base G (atV i) = ranks h A i

theorem align {cat : List Nat} (H : Covered h cat) (G : Graph n)
    (size : G.highCount = h) (pos : 0 < h) :
    ∃ g ∈ cat, Nonempty (Chart G h (rawEdge h g)) := by
  obtain ⟨b,law⟩ := choice_of_labels (actualHigh G) ((actualHighCard G).trans size)
  let M : Rel (Fin h) := fun i j => G.adj (b i) (b j)
  obtain ⟨g,hg,⟨p⟩⟩ := H M (fun _ _ => G.symm _ _) (fun _ => G.loopless _)
  let f : Fin h ↪ Fin n := ⟨fun i => b (p.inv i), fun i j e => by
    have eq : p.inv i = p.inv j := b.injective e
    exact (p.right i).symm.trans ((congrArg p.to eq).trans (p.right j))⟩
  have aligned (i j : Fin h) : (pull G f).adj i j = rawEdge h g i.val j.val := by
    change M (p.inv i) (p.inv j) = maskRel h g i j
    rw [p.adj,p.right,p.right]
  have all : Corr f Finset.univ (actualHigh G) := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := (law x).mp hx
      exact ⟨p.to i,Finset.mem_univ _,congrArg b (p.left i)⟩
    · rintro ⟨i,_,rfl⟩
      exact (law _).mpr ⟨p.inv i,Finset.mem_univ _,rfl⟩
  let a : Nat → Fin n := fun i => if hi : i < h then f ⟨i,hi⟩ else f ⟨0,pos⟩
  have hit (i) (hi : i < h) : a i = f ⟨i,hi⟩ := by simp [a,hi]
  refine ⟨g,hg,⟨⟨a,size,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i hi
    exact (all _).mpr ⟨⟨i,hi⟩,Finset.mem_univ _,(hit i hi).symm⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := (all x).mp hx
    exact ⟨i.val,i.isLt,hit i.val i.isLt⟩
  · intro i hi j hj eq
    rw [hit i hi,hit j hj] at eq
    exact congrArg Fin.val (f.injective eq)
  · intro i hi j hj
    rw [hit i hi,hit j hj]
    exact aligned ⟨i,hi⟩ ⟨j,hj⟩
  intro i hi
  rw [hit i hi]
  unfold base
  rw [← rank_transfer G f all]
  simp only [Graph.trianglesAt,aligned,ranks]

namespace Chart
variable (B : Chart G h A)

def liftSet (K : Guard) := K.toFinset.image B.atV

theorem member {K : Guard} {i : Nat} (hi : i ∈ K) : B.atV i ∈ B.liftSet K :=
  Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,rfl⟩

theorem subset {K : Guard} (valid : ∀ i ∈ K, i < h) : B.liftSet K ⊆ actualHigh G := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact B.inside i (valid i (List.mem_toFinset.mp hi))

theorem size_le {K : Guard} (nd : K.Nodup) : (B.liftSet K).card ≤ K.length :=
  Finset.card_image_le.trans (List.toFinset_card_of_nodup nd).le

theorem count {K : Guard} (nd : K.Nodup) (valid : ∀ i ∈ K, i < h)
    {i} (hi : i < h) : (K.filter (A i)).length = degreeOn G (B.liftSet K) (B.atV i) := by
  have sub : (K.filter (A i)).Nodup := List.filter_sublist.nodup nd
  rw [← List.toFinset_card_of_nodup sub]
  unfold degreeOn
  apply Finset.card_bij (fun j _ => B.atV j)
  · intro j hj
    obtain ⟨jk,ij⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    exact Finset.mem_filter.mpr ⟨B.member jk,(B.edges i hi j (valid j jk)).trans ij⟩
  · intro j hj k hk eq
    exact B.inject j (valid j (List.mem_filter.mp (List.mem_toFinset.mp hj)).1)
      k (valid k (List.mem_filter.mp (List.mem_toFinset.mp hk)).1) eq
  intro x hx
  obtain ⟨xk,ix⟩ := Finset.mem_filter.mp hx
  obtain ⟨j,jk,rfl⟩ := Finset.mem_image.mp xk
  have mem := List.mem_toFinset.mp jk
  rw [B.edges i hi j (valid j mem)] at ix
  exact ⟨j,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem,ix⟩),rfl⟩

def d (i : Nat) := extra G (B.atV i)

theorem exactRank {i} (hi : i < h) : ranks h A i + B.d i = G.trianglesAt (B.atV i) := by
  rw [← B.ranked i hi]
  exact add_rank _ _

theorem good {K : Guard} (ok : Enough h A B.d K) : Good G (B.liftSet K) := by
  intro x hx out
  obtain ⟨i,hi,rfl⟩ := B.onto x hx
  have enough := ok.2.2 i hi (fun ik => out (B.member ik))
  rw [B.count ok.1 ok.2.1 hi] at enough
  exact enough

end Chart

#print axioms align
#print axioms Chart.good
end Formal384b.OddBonus
