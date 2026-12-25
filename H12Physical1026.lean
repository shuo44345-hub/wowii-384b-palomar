module

public import H12GraphTransport
public import H12RoleSort
public import H12WitnessIDs
public import H12NumericKeeperBlock

@[expose] public section

namespace H12Profile1026Emitter
open H12LexMinMatrix (pull Graph)
open H12ExactKeeperClauses (FiveKeep edgeWord orderedID orderedLookup)
open H12TrueFin11TriangleRank (nativeRank)
open H12RoleSort (actual counts sizes1026)

theorem badWord (G : Graph) (sym : ∀ x y, G x y = G y x)
    (loop : ∀ x, G x x = false) (no : ¬ FiveKeep G) :
    ∃ v : Nat → Bool, (∀ i j : V, i ≠ j → v (eid i j) = G i j) ∧ numeric v := by
  obtain ⟨w,rows⟩ := H12ExactKeeperClauses.noKeeperHasWitnessBits G no
  obtain ⟨v,edges,bits⟩ := H12WitnessIDs.extendWord (edgeWord G) w
  have decodeEq : H12NumericKeeperBlock.decoded v = G := by
    refine Eq.trans ?_ (H12ExactKeeperClauses.decodePhysicalWord G sym loop)
    funext i j
    by_cases ij : i < j
    · simp only [H12NumericKeeperBlock.decoded,H12ExactKeeperClauses.decode,if_pos ij]
      exact edges (orderedID i j) ((orderedLookup i j ij).2.1)
    · by_cases ji : j < i
      · simp only [H12NumericKeeperBlock.decoded,H12ExactKeeperClauses.decode,if_neg ij,if_pos ji]
        exact edges (orderedID j i) ((orderedLookup j i ji).2.1)
      · simp [H12NumericKeeperBlock.decoded,H12ExactKeeperClauses.decode,ij,ji]
  refine ⟨v,?_,(H12NumericKeeperBlock.actualRowsIff v).mpr ?_⟩
  · intro i j ne
    have got := congrFun (congrFun decodeEq i) j
    rcases lt_or_gt_of_ne ne with lt | gt
    · simpa only [eid,oi,H12NumericKeeperBlock.oi,H12NumericKeeperBlock.decoded,if_pos lt] using got
    · simpa only [eid,oi,H12NumericKeeperBlock.oi,H12NumericKeeperBlock.decoded,if_neg (not_lt.mpr (le_of_lt gt)),if_pos gt]
        using got
  · rw [decodeEq]
    constructor
    · intro d hd
      obtain ⟨x,hx,chosen⟩ := rows.1 d hd
      exact ⟨x,hx,(bits d hd x hx).trans chosen⟩
    · intro d hd x hx select y z yz dy dz
      exact rows.2 d hd x hx ((bits d hd x hx).symm.trans select) y z yz dy dz

theorem pullHypotheses (G : Graph) (sym : ∀ i j, G i j = G j i)
    (loop : ∀ i, G i i = false) (adj : G 0 1 = true)
    (mn : ∀ x, 3 ≤ degree G x) (gt : nativeRank G 1 < nativeRank G 0)
    (no : ¬ FiveKeep G) (σ : Equiv.Perm V) (f0 : σ 0 = 0) (f1 : σ 1 = 1) :
    (∀ i j, pull G σ i j = pull G σ j i) ∧ (∀ i, pull G σ i i = false) ∧
      pull G σ 0 1 = true ∧ (∀ x, 3 ≤ degree (pull G σ) x) ∧
      nativeRank (pull G σ) 1 < nativeRank (pull G σ) 0 ∧ ¬ FiveKeep (pull G σ) := by
  refine ⟨fun i j => sym (σ i) (σ j),fun i => loop (σ i),?_,?_,?_,?_⟩
  · simpa only [pull,f0,f1] using adj
  · intro x
    rw [degreePull]
    exact mn _
  · rw [nativeRankPull G sym 1 σ,nativeRankPull G sym 0 σ,f0,f1]
    exact gt
  · exact fun bad => no (keeperBack G σ f0 f1 bad)

/-- No supplied role ordering, canonical labels, edge word, keeper bits,
    auxiliary gates, or providers. Hypotheses are on the actual adjacency
    and the six fiber cardinalities (the two singletons plus 1,0,2,6). -/
theorem physicalReflection1026 (G : Graph) (sym : ∀ i j, G i j = G j i)
    (loop : ∀ i, G i i = false) (adj : G 0 1 = true)
    (mn : ∀ x, 3 ≤ degree G x) (gt : nativeRank G 1 < nativeRank G 0)
    (profile : ∀ j, counts (actual G) j = sizes1026 j)
    (no : ¬ FiveKeep G) : ∃ out, holds out full := by
  obtain ⟨π,p0,p1,h0,h1⟩ := H12RoleSort.sort1026 G sym loop adj profile
  obtain ⟨s,l,a,m,g,n⟩ := pullHypotheses G sym loop adj mn gt no π p0 p1
  let F := pull G π
  obtain ⟨σ,_,f0,f1,_,r0,r1,_,canon⟩ := normalizeIncidences1026 F s h0 h1
  obtain ⟨s',l',a',m',g',n'⟩ := pullHypotheses F s l a m g n σ f0 f1
  obtain ⟨w,edges,numericRows⟩ := badWord (pull F σ) s' l' n'
  obtain ⟨out,_,ok⟩ := completeCanonicalProfile1026 (pull F σ) w edges a' m' r0 r1 g'
    (canon w edges) numericRows
  exact ⟨out,ok⟩

#print axioms H12Profile1026Emitter.badWord
#print axioms H12Profile1026Emitter.physicalReflection1026
end H12Profile1026Emitter
