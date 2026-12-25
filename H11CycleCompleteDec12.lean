module

public import H11CycleAdjacentEdgeDec12
public import H11CycleAdjacentOpenDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n} {F : Physical G}

theorem Cycle.Obstacle.impossible (B : Cycle.Obstacle G) : False := by
  obtain ⟨C,normal⟩ := B.normalize
  rcases normal with one | adj | same | opposite
  · exact C.noSingle one
  · by_cases edge : G.adj C.x C.y = true
    · exact C.noAdjacentEdge adj edge
    · exact C.noAdjacentOpen adj edge
  · exact C.noSameSide same
  · exact C.noDiameter opposite

/-- A copy of C6 in any nonhub link suffices. Extra chords and
further neighbors of f are unrestricted. -/
theorem originalOfSixRing (A : Frame F) (f : Fin n) (fu : f ∈ F.U) (D : SixRing F f) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  rcases D.reduce A fu with done | rest
  · exact done
  obtain ⟨R⟩ := rest
  by_contra no
  exact Cycle.Obstacle.impossible (G := G) ⟨F,A,f,fu,D,R,no⟩

theorem originalOfEightSpokes (A : Frame F) (f : Fin n) (fu : f ∈ F.U)
    {k : Nat} (long : 8 ≤ k) (v : Fin k → Fin n) (inj : Function.Injective v)
    (inside : ∀ i, v i ∈ F.U) (spoke : ∀ i, G.adj f (v i) = true) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  have sub : Finset.univ.image v ⊆ nbr G F.U f := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨inside i,spoke i⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at cap
  exact originalOfAtMostOneMiss A f fu (atMostOneOfDense F f fu (long.trans cap))

abbrev onRim {k : Nat} (i j : Fin k) : Prop :=
  (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val

theorem twoOnRim {k : Nat} (large : 3 ≤ k) (i : Fin k) :
    ∃ a b : Fin k, a ≠ b ∧ onRim i a ∧ onRim i b := by
  by_cases zero : i.val = 0
  · refine ⟨⟨1,by omega⟩,⟨k-1,by omega⟩,?_,Or.inl ?_,Or.inr ?_⟩
    · exact fun h => (show 1 ≠ k-1 by omega) (congrArg Fin.val h)
    · change (i.val + 1) % k = 1
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · change (k-1+1) % k = _
      rw [show k-1+1 = k by omega,Nat.mod_self,zero]
  by_cases last : i.val + 1 = k
  · refine ⟨⟨0,by omega⟩,⟨i.val-1,by omega⟩,?_,Or.inl ?_,Or.inr ?_⟩
    · exact fun h => (show 0 ≠ i.val-1 by omega) (congrArg Fin.val h)
    · rw [last,Nat.mod_self]
    · change (i.val - 1 + 1) % k = i.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · refine ⟨⟨i.val+1,by omega⟩,⟨i.val-1,by omega⟩,?_,Or.inl ?_,Or.inr ?_⟩
    · exact fun h => (show i.val+1 ≠ i.val-1 by omega) (congrArg Fin.val h)
    · rw [Nat.mod_eq_of_lt (by omega)]
    · change (i.val - 1 + 1) % k = i.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- Native graph-only statement. The spokes and rim derive every
degree hypothesis; no separate rank list or guard data are required. -/
theorem nativeWheel (P : LoneTipPair G) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (f : Fin n) (off : f ≠ P.hub)
    {k : Nat} (length : k = 6 ∨ 8 ≤ k) (v : Fin k → Fin n) (inj : Function.Injective v)
    (outside : ∀ i, v i ≠ P.hub) (spoke : ∀ i, G.adj f (v i) = true)
    (rim : ∀ i j, onRim i j → G.adj (v i) (v j) = true) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  have large : 3 ≤ k := by omega
  have card := degreeLower G f (Finset.univ.image v) (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact spoke i)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at card
  have fu : f ∈ (physicalOfLone P h).U := Finset.mem_erase.mpr ⟨off,(memHigh G _).mpr (large.trans card)⟩
  have high (i : Fin k) : 3 ≤ G.degree (v i) := by
    obtain ⟨a,b,ab,ia,ib⟩ := twoOnRim large i
    exact degreeAtLeastThree G (v i) f (v a) (v b)
      (edgeNe G (spoke a)) (edgeNe G (spoke b)) (fun e => ab (inj e))
      ((G.symm _ _).trans (spoke i)) (rim i a ia) (rim i b ib)
  have points (i : Fin k) : v i ∈ (physicalOfLone P h).U :=
    Finset.mem_erase.mpr ⟨outside i,(memHigh G _).mpr (high i)⟩
  have done : ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
    rcases length with rfl | long
    · exact originalOfSixRing (frameOfLone P q h) f fu ⟨v,inj,points,spoke,rim⟩
    · exact originalOfEightSpokes (frameOfLone P q h) f fu long v inj points spoke
  obtain ⟨S,ok,seven,gm⟩ := done
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

theorem nativeSixRing (P : LoneTipPair G) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (f : Fin n) (off : f ≠ P.hub) (v : Fin 6 → Fin n) (inj : Function.Injective v)
    (outside : ∀ i, v i ≠ P.hub) (spoke : ∀ i, G.adj f (v i) = true)
    (rim : ∀ i j, cyclic6 i j → G.adj (v i) (v j) = true) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 :=
  nativeWheel P q h f off (Or.inl rfl) v inj outside spoke rim

#print axioms Cycle.Obstacle.impossible
#print axioms originalOfSixRing
#print axioms nativeSixRing
#print axioms nativeWheel
end Formal384b.H11SinglePendant
