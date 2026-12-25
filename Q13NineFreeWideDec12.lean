module

public import Q13NineWideDec12

@[expose] public section

namespace Formal384b.Q13Nine
open H11Rank (edgeCount nbr degreeOn)
set_option maxHeartbeats 320000
variable {n : Nat}

def freeRank (G : Graph n) (F : Finset (Fin n)) (x : Fin n) : Nat := edgeCount G (nbr G F x)
def freeTop (G : Graph n) (F U A : Finset (Fin n)) (x : Fin n) : Nat :=
  (if x ∈ U then freeRank G F x else freeRank G F x + 2 * degreeOn G (F \ U) x + 1) +
    if x ∈ A then 1 else 0
def freeDemand (G : Graph n) (F U A : Finset (Fin n)) (x : Fin n) : Nat :=
  if x ∈ A then 0 else if x ∈ U then 2 else if degreeOn G F x ≤ 1 then 0 else 1

structure FreeWideInput (G : Graph n) (F U A : Finset (Fin n)) : Prop where
  nine : F.card = 9
  subU : U ⊆ F
  subA : A ⊆ F \ U
  floor : ∀ x ∈ U, 2 ≤ freeRank G F x
  separate : Set.InjOn (freeRank G F) (↑U : Set (Fin n))
  capacity : ∀ k, (F.filter (fun x => freeTop G F U A x ≤ k+1)).card ≤ k
  limit : A.Nonempty → (U.filter (fun x => freeRank G F x ≤ 7)).card ≤ 5

theorem NineWideLaw.free (law : NineWideLaw) (G : Graph n) (F U A : Finset (Fin n))
    (raw : FreeWideInput G F U A) :
    ∃ K ⊆ F, K.card = 3 ∧ ∀ x ∈ F, x ∉ K → freeDemand G F U A x ≤ degreeOn G K x := by
  obtain ⟨f,allF⟩ := choice_of_labels F raw.nine
  let J := pull G f
  let T := Finset.univ.filter (fun i => f i ∈ U)
  let B := Finset.univ.filter (fun i => f i ∈ A)
  have mT (i : I) : i ∈ T ↔ f i ∈ U := by simp [T]
  have mB (i : I) : i ∈ B ↔ f i ∈ A := by simp [B]
  have outside : Corr f (Finset.univ \ T) (F \ U) := by
    intro y
    constructor
    · intro hy
      obtain ⟨yf,yu⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨i,iu,rfl⟩ := (allF y).mp yf
      exact ⟨i,Finset.mem_sdiff.mpr ⟨iu,fun hi => yu ((mT i).mp hi)⟩,rfl⟩
    · rintro ⟨i,ih,rfl⟩
      obtain ⟨iu,it⟩ := Finset.mem_sdiff.mp ih
      exact Finset.mem_sdiff.mpr ⟨(allF _).mpr ⟨i,iu,rfl⟩,fun h => it ((mT i).mpr h)⟩
  have tri (i : I) : J.trianglesAt i = freeRank G F (f i) := rank_transfer G f allF i
  have cost (i : I) : wideTop J T B i = freeTop G F U A (f i) := by
    have dd : degreeOn J (Finset.univ \ T) i = degreeOn G (F \ U) (f i) := degree_transfer G f outside i
    simp only [wideTop,nTop,freeTop,tri i,dd,mT i,mB i]
  have need (i : I) : wideDemand J T B i = freeDemand G F U A (f i) := by
    have dd : J.degree i = degreeOn G F (f i) := (total_degree J i).trans (degree_transfer G f allF i)
    simp only [wideDemand,nDemand,freeDemand,dd,mT i,mB i]
  have input : NineWideInput J T B := by
    constructor
    · intro i hi
      have remote := (Finset.mem_sdiff.mp (raw.subA ((mB i).mp hi))).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun ti => remote ((mT i).mp ti)⟩
    · intro i hi
      rw [tri i]
      exact raw.floor _ ((mT i).mp hi)
    · intro i hi j hj eq
      apply f.injective
      apply raw.separate ((mT i).mp hi) ((mT j).mp hj)
      rw [← tri i,← tri j]
      exact eq
    · intro k
      refine Nat.le_trans (filtered_bound f allF ?_) (raw.capacity k)
      intro i hi
      exact (cost i) ▸ hi
    · rintro ⟨i,hi⟩
      refine Nat.le_trans ?_ (raw.limit ⟨f i,(mB i).mp hi⟩)
      rw [← Finset.card_image_of_injective _ f.injective]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨jt,small⟩ := Finset.mem_filter.mp hj
      rw [tri j] at small
      exact Finset.mem_filter.mpr ⟨(mT j).mp jt,small⟩
  obtain ⟨K,three,pay⟩ := law J T B input
  refine ⟨K.image f,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (allF _).mpr ⟨i,Finset.mem_univ _,rfl⟩
  · rw [Finset.card_image_of_injective _ f.injective,three]
  · intro x xf out
    obtain ⟨i,_,rfl⟩ := (allF x).mp xf
    have ik : i ∉ K := fun hi => out (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    have corr : Corr f K (K.image f) := fun _ => Finset.mem_image
    rw [← need i,← degree_transfer G f corr i]
    exact pay i ik

#print axioms NineWideLaw.free
end Formal384b.Q13Nine
