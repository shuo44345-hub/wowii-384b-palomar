module

public import Q13NineOriginalDec12

@[expose] public section
/-! Relabel the induced free graph *without* preserving the order of a
pair: count each edge twice when transporting the triangular ranks. -/
namespace Formal384b.Q13Nine
open K7PhysicalRank (V)
open H11Rank (nbr degreeOn edgeCount actualLinkEdges twiceEdges)
set_option maxHeartbeats 240000

abbrev I := Fin 9

def nTop (J : Graph 9) (U : Finset I) (x : I) : Nat :=
  if x ∈ U then J.trianglesAt x else J.trianglesAt x + 2*degreeOn J (Finset.univ \ U) x + 1
def nDemand (J : Graph 9) (U : Finset I) (x : I) : Nat :=
  if x ∈ U then 2 else if J.degree x ≤ 1 then 0 else 1

structure NineInput (J : Graph 9) (U : Finset I) : Prop where
  floor : ∀ x ∈ U, 2 ≤ J.trianglesAt x
  separate : Set.InjOn J.trianglesAt (↑U : Set I)
  capacity : ∀ k, (Finset.univ.filter (fun x => nTop J U x ≤ k+1)).card ≤ k

def NineTriple (J : Graph 9) (U : Finset I) : Prop :=
  ∃ K : Finset I, K.card = 3 ∧ ∀ x, x ∉ K → nDemand J U x ≤ degreeOn J K x

def NineLaw : Prop := ∀ (J : Graph 9) (U : Finset I), NineInput J U → NineTriple J U

section Transport
variable {m n : Nat}

def pull (G : Graph n) (f : Fin m ↪ Fin n) : Graph m where
  adj x y := G.adj (f x) (f y)
  symm x y := G.symm _ _
  loopless x := G.loopless _

def Corr (f : Fin m ↪ Fin n) (X : Finset (Fin m)) (D : Finset (Fin n)) : Prop :=
  ∀ y, y ∈ D ↔ ∃ i ∈ X, f i = y

theorem degree_transfer (G : Graph n) (f : Fin m ↪ Fin n)
    {X : Finset (Fin m)} {D : Finset (Fin n)} (h : Corr f X D) (x : Fin m) :
    degreeOn (pull G f) X x = degreeOn G D (f x) := by
  unfold degreeOn
  apply Finset.card_bij (fun i _ => f i)
  · intro i hi
    obtain ⟨ix,edge⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(h _).mpr ⟨i,ix,rfl⟩,edge⟩
  · exact fun _ _ _ _ e => f.injective e
  · intro y hy
    obtain ⟨yd,edge⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,ix,rfl⟩ := (h y).mp yd
    exact ⟨i,Finset.mem_filter.mpr ⟨ix,edge⟩,rfl⟩

theorem edge_transfer (G : Graph n) (f : Fin m ↪ Fin n)
    {X : Finset (Fin m)} {D : Finset (Fin n)} (h : Corr f X D) :
    edgeCount (pull G f) X = edgeCount G D := by
  have eq : (∑ x ∈ X, degreeOn (pull G f) X x) = ∑ y ∈ D, degreeOn G D y := by
    apply Finset.sum_bij (fun i _ => f i)
    · exact fun i hi => (h _).mpr ⟨i,hi,rfl⟩
    · exact fun _ _ _ _ e => f.injective e
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := (h y).mp hy
      exact ⟨i,hi,rfl⟩
    · exact fun i _ => degree_transfer G f h i
  rw [twiceEdges,twiceEdges] at eq
  omega

theorem rank_transfer (G : Graph n) (f : Fin m ↪ Fin n)
    {D : Finset (Fin n)} (h : Corr f Finset.univ D) (x : Fin m) :
    (pull G f).trianglesAt x = edgeCount G (nbr G D (f x)) := by
  rw [actualLinkEdges _ Finset.univ x (Finset.mem_univ _) (fun _ _ _ _ _ => Finset.mem_univ _)]
  apply edge_transfer G f
  intro y
  constructor
  · intro hy
    obtain ⟨yd,edge⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,ix,rfl⟩ := (h y).mp yd
    exact ⟨i,Finset.mem_filter.mpr ⟨ix,edge⟩,rfl⟩
  · rintro ⟨i,ix,rfl⟩
    obtain ⟨iu,edge⟩ := Finset.mem_filter.mp ix
    exact Finset.mem_filter.mpr ⟨(h _).mpr ⟨i,iu,rfl⟩,edge⟩

theorem total_degree (J : Graph m) (x : Fin m) : J.degree x = degreeOn J Finset.univ x := by
  let L := (List.finRange m).filter (J.adj x)
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange m)
  have eq : L.toFinset = Finset.univ.filter (fun i => J.adj x i = true) := by
    ext i
    simp [L]
  change L.length = _
  rw [← List.toFinset_card_of_nodup nd,eq]
  rfl

theorem choice_of_labels (F : Finset (Fin n)) (size : F.card = m) :
    ∃ f : Fin m ↪ Fin n, Corr f Finset.univ F := by
  let e := (Finset.equivFinOfCardEq size).symm
  let f : Fin m ↪ Fin n := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨f,?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨i,hi⟩ := e.surjective ⟨y,h⟩
    exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  · rintro ⟨i,_,rfl⟩
    exact (e i).property

theorem filtered_bound (f : Fin m ↪ Fin n) {D : Finset (Fin n)}
    (h : Corr f Finset.univ D) {P : Fin m → Prop} {Q : Fin n → Prop}
    [DecidablePred P] [DecidablePred Q] (imp : ∀ i, P i → Q (f i)) :
    (Finset.univ.filter P).card ≤ (D.filter Q).card := by
  rw [← Finset.card_image_of_injective _ f.injective]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨iu,pi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨(h _).mpr ⟨i,iu,rfl⟩,imp i pi⟩

end Transport

theorem uniform_of_nine (law : NineLaw) : Uniform := by
  intro G F U raw
  obtain ⟨f,allF⟩ := choice_of_labels F raw.nine
  let J := pull G f
  let T := Finset.univ.filter (fun i => f i ∈ U)
  have mT (i : I) : i ∈ T ↔ f i ∈ U := by simp [T]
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
  have tri (i : I) : J.trianglesAt i = r G F (f i) := rank_transfer G f allF i
  have cost (i : I) : nTop J T i = top G F U (f i) := by
    have dd : degreeOn J (Finset.univ \ T) i = d G F U (f i) := degree_transfer G f outside i
    simp only [nTop,top,tri i,dd,mT i]
  have need (i : I) : nDemand J T i = demand G F U (f i) := by
    have dd : J.degree i = degreeOn G F (f i) := (total_degree J i).trans (degree_transfer G f allF i)
    simp only [nDemand,demand,dd,mT i]
  have input : NineInput J T := by
    constructor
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
  obtain ⟨K,three,pay⟩ := law J T input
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

theorem original_of_nine (law : NineLaw) (G : Graph 13) (z v : V)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1) (deg : G.degree v = 2) :
    ∃ S, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ 6 :=
  original (uniform_of_nine law) G z v q leaf deg

#print axioms rank_transfer
#print axioms uniform_of_nine
#print axioms original_of_nine
end Formal384b.Q13Nine
