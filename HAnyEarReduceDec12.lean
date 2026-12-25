module

public import HAnyEarPositiveDec12
public import H12Trim

@[expose] public section

/-! The triangle support subgraph may be disconnected. The only
remaining extremal input expected here is accordingly *not* assumed
connected. Restricting all pairs preserves rank, not graph distance. -/
namespace Formal384b.FreeEar
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H11Rank (degreeOn nbr twiceEdges)
open H11Strict (degreeAll trueRank)
open H12Trim (restrict supportedEdges spectrum liftOmission)
set_option maxHeartbeats 260000
variable {n : Nat}

def core (G : Graph n) : Graph n := restrict G Finset.univ

def Paid (J : Graph n) : Prop :=
  ∀ x y, J.adj x y = true → ∃ z, J.adj x z = true ∧ J.adj y z = true

theorem core_paid (G : Graph n) : Paid (core G) := by
  intro x y xy
  obtain ⟨z,_,xz,yz⟩ := supportedEdges G Finset.univ x (Finset.mem_univ _) y
    (Finset.mem_univ _) xy
  exact ⟨z,xz,yz⟩

theorem core_rank (G : Graph n) (x : Fin n) :
    (core G).trianglesAt x = G.trianglesAt x :=
  H12Trim.rank G Finset.univ (fun _ _ _ _ _ _ _ => Finset.mem_univ _) x

theorem core_q (G : Graph n) : triangleValueCount (core G) = triangleValueCount G :=
  spectrum G Finset.univ (fun _ _ _ _ _ _ _ => Finset.mem_univ _)

theorem core_lift (G : Graph n) (ok : Win (core G)) : Win G := by
  obtain ⟨S,om,many⟩ := (target_iff_omittable (core G)).mp ok
  rw [core_q] at many
  exact (target_iff_omittable G).mpr ⟨S,liftOmission G Finset.univ S om,many⟩

/-- A vertex in a triangle-supported graph uses at least one link
incidence per neighbor. This calculation does not require distinct ranks. -/
theorem paid_rank (J : Graph n) (paid : Paid J) (v : Fin n) :
    J.degree v ≤ 2 * J.trianglesAt v := by
  let N := nbr J Finset.univ v
  have pos (y : Fin n) (hy : y ∈ N) : 1 ≤ degreeOn J N y := by
    obtain ⟨_,vy⟩ := Finset.mem_filter.mp hy
    obtain ⟨w,vw,yw⟩ := paid v y vy
    exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,vw⟩,yw⟩⟩
  have sum := Finset.sum_le_sum pos
  have eq : (∑ _ ∈ N, 1) = J.degree v := by
    rw [← degreeAll]
    change _ = (nbr J Finset.univ v).card
    simp [N]
  rw [eq,twiceEdges] at sum
  rw [trueRank]
  exact sum

theorem core_inside (G : Graph n) : actualHigh (core G) ⊆ actualHigh G := by
  intro v hv
  have high := (memHigh (core G) v).mp hv
  apply (memHigh G v).mpr
  apply Nat.le_trans high
  rw [← degreeAll,← degreeAll]
  unfold degreeOn
  apply Finset.card_le_card
  intro u hu
  obtain ⟨all,vu⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨all,H12Trim.original G Finset.univ vu⟩

theorem retained (G : Graph n) (equal : (core G).highCount = G.highCount) :
    ∀ v ∈ actualHigh G, 2 ≤ G.trianglesAt v := by
  have eq : actualHigh (core G) = actualHigh G :=
    Finset.eq_of_subset_of_card_le (core_inside G) (by rw [actualHighCard,actualHighCard,equal])
  intro v hv
  rw [← eq] at hv
  have hi := (memHigh _ _).mp hv
  have cost := paid_rank (core G) (core_paid G) v
  rw [core_rank] at cost
  omega

/-- Exact reduction for any q ≥ 2. Only the case q = h + 2 on the
triangle support graph is passed to the caller. -/
theorem reduce (G : Graph n) (con : Connected G) (large : 2 ≤ triangleValueCount G)
    (tight : ∀ J : Graph n, triangleValueCount J = triangleValueCount G →
      triangleValueCount J = J.highCount + 2 → Paid J →
        gammaTwo J ≤ n - (triangleValueCount J + 1)/2) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  by_cases plenty : triangleValueCount G ≤ G.highCount
  · exact plentiful G plenty
  have sub := Finset.card_le_card (core_inside G)
  rw [actualHighCard,actualHighCard] at sub
  have eq := core_q G
  have cap := (core G).triangleValueCount_le_highCount_add_two
  by_cases endcase : triangleValueCount (core G) = (core G).highCount + 2
  · exact core_lift G (tight (core G) eq endcase (core_paid G))
  exact one_more G con (by omega) (by omega) (retained G (by omega))

#print axioms core_paid
#print axioms core_lift
#print axioms paid_rank
#print axioms retained
#print axioms reduce
end Formal384b.FreeEar
