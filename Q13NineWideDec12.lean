module

public import Q13NineProjectDec12

@[expose] public section

namespace Formal384b.Q13Nine
open H11Rank (degreeOn)
set_option maxHeartbeats 180000

def wideTop (J : Graph 9) (U A : Finset I) (x : I) : Nat :=
  nTop J U x + if x ∈ A then 1 else 0
def wideDemand (J : Graph 9) (U A : Finset I) (x : I) : Nat :=
  if x ∈ A then 0 else nDemand J U x

structure NineWideInput (J : Graph 9) (U A : Finset I) : Prop where
  sub : A ⊆ Finset.univ \ U
  floor : ∀ x ∈ U, 2 ≤ J.trianglesAt x
  separate : Set.InjOn J.trianglesAt (↑U : Set I)
  capacity : ∀ k, (Finset.univ.filter (fun x => wideTop J U A x ≤ k+1)).card ≤ k
  limit : A.Nonempty → (U.filter (fun x => J.trianglesAt x ≤ 7)).card ≤ 5

def NineWideTriple (J : Graph 9) (U A : Finset I) : Prop :=
  ∃ K : Finset I, K.card = 3 ∧ ∀ x, x ∉ K → wideDemand J U A x ≤ degreeOn J K x

def NineWideLaw : Prop :=
  ∀ (J : Graph 9) (U A : Finset I), NineWideInput J U A → NineWideTriple J U A

theorem NineWideLaw.toNineLaw (law : NineWideLaw) : NineLaw := by
  intro J U input
  have wide : NineWideInput J U ∅ := by
    refine ⟨Finset.empty_subset _,input.floor,input.separate,?_,?_⟩
    · intro k
      simpa [wideTop] using input.capacity k
    · rintro ⟨x,hx⟩
      exact False.elim (Finset.notMem_empty x hx)
  simpa [NineWideTriple,NineTriple,wideDemand] using law J U ∅ wide

#print axioms NineWideLaw.toNineLaw
end Formal384b.Q13Nine
