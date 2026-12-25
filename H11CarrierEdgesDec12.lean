module

public import H11ShortLowDec12
public import H11NoOrdinaryDec12

@[expose] public section

namespace Formal384b.H11Carry
open H11SinglePendant H11Rank H11Reserve
variable {n : Nat}

/-- Charge each link edge to the high-high graph, or to one of
    its endpoints in a chosen set C of low sites. -/
theorem charge (G : Graph n) (N H C : Finset (Fin n))
    (cover : ∀ u ∈ N, ∀ v ∈ N, G.adj u v = true →
      (u ∈ H ∧ v ∈ H) ∨ u ∈ C ∨ v ∈ C) :
    edgeCount G N ≤ edgeCount G (N.filter (· ∈ H)) +
      ∑ u ∈ N.filter (· ∈ C), degreeOn G N u := by
  let e := oriented G
  have row (u : Fin n) (hu : u ∈ N) (v : Fin n) (hv : v ∈ N) :
      e u v ≤ (if u ∈ H then if v ∈ H then e u v else 0 else 0) +
        ((if u ∈ C then e u v else 0) + (if v ∈ C then e u v else 0)) := by
    by_cases live : G.adj u v = true
    · rcases cover u hu v hv live with ⟨uh,vh⟩|uc|vc
      · rw [if_pos uh,if_pos vh]; omega
      · rw [if_pos uc]; omega
      · rw [if_pos vc]; omega
    simp [e,oriented,live]
  have all := Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (row u hu))
  have a : (∑ u ∈ N, ∑ v ∈ N,
      if u ∈ H then if v ∈ H then e u v else 0 else 0) =
      edgeCount G (N.filter (· ∈ H)) := by
    unfold edgeCount
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases uh : u ∈ H
    · simp only [if_pos uh,Finset.sum_filter,e]
    simp [uh]
  have b : (∑ u ∈ N, ∑ v ∈ N, if u ∈ C then e u v else 0) =
      ∑ u ∈ N.filter (· ∈ C), ∑ v ∈ N, e u v := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases uc : u ∈ C <;> simp [uc]
  have c : (∑ u ∈ N, ∑ v ∈ N, if v ∈ C then e u v else 0) =
      ∑ v ∈ N.filter (· ∈ C), ∑ u ∈ N, e u v := by
    rw [Finset.sum_comm,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases vc : v ∈ C <;> simp [vc]
  simp only [Finset.sum_add_distrib] at all
  rw [a,b,c,←Finset.sum_add_distrib] at all
  simp only [degreeSplit]
  exact all

def Carries (G : Graph n) (C : Finset (Fin n)) : Prop :=
  ∀ x ∈ actualHigh G, ∀ a b, G.adj x a = true → G.adj x b = true → G.adj a b = true →
    (a ∈ actualHigh G ∧ b ∈ actualHigh G) ∨ a ∈ C ∨ b ∈ C

theorem lowLink (G : Graph n) (x a : Fin n) (xa : G.adj x a = true)
    (da : G.degree a = 2) : degreeOn G (nbr G Finset.univ x) a ≤ 1 := by
  let K := (nbr G Finset.univ x).filter (fun b => G.adj a b = true)
  have out : x ∉ K := by simp [K,nbr,G.loopless]
  have bound := degreeLower G a (insert x K) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | tn
    · exact (G.symm _ _).trans xa
    exact (Finset.mem_filter.mp tn).2)
  rw [Finset.card_insert_of_notMem out,da] at bound
  change K.card ≤ 1
  omega

theorem rankCharge (G : Graph n) (C : Finset (Fin n)) (car : Carries G C)
    (two : ∀ a ∈ C, G.degree a = 2) (x : Fin n) (xh : x ∈ actualHigh G) :
    G.trianglesAt x ≤ edgeCount G (nbr G (actualHigh G) x) + degreeOn G C x := by
  let N := nbr G Finset.univ x
  have ct := charge G N (actualHigh G) C (by
    intro a ha b hb e
    exact car x xh a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 e)
  have nh : N.filter (· ∈ actualHigh G) = nbr G (actualHigh G) x := by
    ext y; simp [N,nbr,and_comm]
  have nc : (N.filter (· ∈ C)).card = degreeOn G C x := by
    unfold degreeOn
    congr 1
    ext y; simp [N,nbr,and_comm]
  have estimate (a : Fin n) (ha : a ∈ N.filter (· ∈ C)) : degreeOn G N a ≤ 1 := by
    obtain ⟨an,ac⟩ := Finset.mem_filter.mp ha
    exact lowLink G x a (Finset.mem_filter.mp an).2 (two a ac)
  have small := Finset.sum_le_sum estimate
  rw [constantCount,one_mul,nc] at small
  rw [nh] at ct
  rw [actualLinkEdges G Finset.univ x (Finset.mem_univ _) (fun _ _ _ _ _ => Finset.mem_univ _)]
  exact ct.trans (Nat.add_le_add_left small _)

#print axioms charge
#print axioms rankCharge
end Formal384b.H11Carry
