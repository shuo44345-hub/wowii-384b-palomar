module

public import H11LinkSevenDec12

@[expose] public section

/-! A triangle handshake on an arbitrary vertex set of the actual graph.
No assumption on low vertices or high degrees is needed here. -/
namespace Formal384b.H11Rank
open H11SinglePendant
variable {n : Nat}

def rooted (G : Graph n) (x y z : Fin n) : Nat :=
  if G.adj x y = true then
    (if G.adj x z = true then oriented G y z else 0)
  else 0

def sorted (G : Graph n) (x y z : Fin n) : Nat :=
  if x.val < y.val ∧ y.val < z.val ∧ G.adj x y = true ∧
      G.adj x z = true ∧ G.adj y z = true then 1 else 0

theorem rootEdges (G : Graph n) (H : Finset (Fin n)) (x : Fin n) :
    edgeCount G (nbr G H x) = ∑ y ∈ H, ∑ z ∈ H, rooted G x y z := by
  unfold edgeCount nbr
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_filter]
  by_cases xy : G.adj x y = true <;> simp [rooted,xy]

theorem rootSort (G : Graph n) (x y z : Fin n) :
    rooted G x y z = sorted G x y z + sorted G y x z + sorted G y z x := by
  unfold rooted oriented sorted
  simp only [G.symm y x,G.symm z x]
  by_cases xy : G.adj x y = true
  · by_cases xz : G.adj x z = true
    · by_cases yz : G.adj y z = true
      · have nd : x.val ≠ y.val := fun h => edgeNe G xy (Fin.ext h)
        have ne : x.val ≠ z.val := fun h => edgeNe G xz (Fin.ext h)
        by_cases lt : y.val < z.val
        · by_cases a : x.val < y.val
          · simp [xy,xz,yz,lt,a,show ¬ y.val < x.val by omega,show ¬ z.val < x.val by omega]
          · have b : y.val < x.val := by omega
            by_cases c : x.val < z.val
            · simp [xy,xz,yz,lt,a,b,c,show ¬ z.val < x.val by omega]
            · simp [xy,xz,yz,lt,a,b,c,show z.val < x.val by omega]
        · simp [xy,xz,yz,lt]
          omega
      · simp [yz]
    · simp [xz]
  · simp [xy]

theorem triangleHandshake (G : Graph n) (H : Finset (Fin n)) :
    ∃ t : Nat, (∑ x ∈ H, edgeCount G (nbr G H x)) = 3 * t := by
  let t := ∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ H, sorted G x y z
  have second : (∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ H, sorted G y x z) = t := Finset.sum_comm
  have third : (∑ x ∈ H, ∑ y ∈ H, ∑ z ∈ H, sorted G y z x) = t := by
    rw [Finset.sum_comm]
    unfold t
    apply Finset.sum_congr rfl
    intro y _
    exact Finset.sum_comm
  refine ⟨t,?_⟩
  simp only [rootEdges,rootSort,Finset.sum_add_distrib]
  rw [second,third]
  change t + t + t = _
  omega

#print axioms triangleHandshake
end Formal384b.H11Rank
