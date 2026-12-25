module

public import HAnyOne
public import HAnyLift

@[expose] public section

namespace Formal384b.HubPath
open H11Rank (degreeOn nbr Supported splitHubRank)
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H12Trim (restrict)
variable {n : Nat} {G : Graph n}

def Paid (G : Graph n) (H : Finset (Fin n)) :=
  ∀ u ∈ H, ∀ v ∈ H, G.adj u v = true → ∃ w ∈ H, G.adj u w = true ∧ G.adj v w = true

def AtMostOne (G : Graph n) (H : Finset (Fin n)) (s : Fin n) :=
  ∀ e, Cubic G H s e → ∀ v, Cubic G H s v → v = e

theorem Core.fragileCubic (A : Core G) (paid : Paid G A.H)
    (v : Fin n) (fv : A.Fragile v) : Cubic G A.H A.s v := by
  obtain ⟨vk,sv,mode⟩ := fv
  refine ⟨vk,sv,?_⟩
  rcases mode with c|⟨low,bare⟩
  · exact c
  let K := A.H.erase A.s
  let N := nbr G K v
  have vh := (Finset.mem_erase.mp vk).2
  have vs := (G.symm _ _).trans sv
  have sees (t) (tn : t ∈ N) : G.adj A.s t = true := by
    obtain ⟨tk,vt⟩ := Finset.mem_filter.mp tn
    have th := (Finset.mem_erase.mp tk).2
    obtain ⟨w,wh,vw,tw⟩ := paid v vh t th vt
    have ws : w = A.s := by
      by_contra ne
      exact bare t tk vt w (Finset.mem_erase.mpr ⟨ne,wh⟩) vw tw
    subst w
    exact (G.symm _ _).trans tw
  have all : degreeOn G N A.s = degreeOn G K v :=
    congrArg Finset.card (Finset.filter_eq_self.mpr sees)
  have sup : Supported G (insert A.s K) v := by
    rw [Finset.insert_erase A.hs]
    exact A.rigid.sup v vh
  have count := splitHubRank G K A.s v (Finset.notMem_erase _ _) vk sup
  rw [if_pos vs,all] at count
  have back := H12Two.degInsert G v A.s K (Finset.notMem_erase _ _)
  rw [Finset.insert_erase A.hs,vs,Bool.toNat_true] at back
  have lo := A.floor v vk
  omega

theorem Core.paidPass (A : Core G) (paid : Paid G A.H)
    (one : AtMostOne G A.H A.s) : Pass G A.H A.s := by
  apply A.zeroOrOne
  · intro e ce
    exact paid A.s A.hs e (Finset.mem_erase.mp ce.1).2 ce.2.1
  exact fun e ce v fv => one e ce v (A.fragileCubic paid v fv)

/-- No hypothesis about supported edges on the original G. The residual
    degree is measured after removing the one real high contact s. -/
theorem zero (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : H.card+1 ≤ triangleValueCount G)
    (low : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (mn : ∀ v ∈ H.erase s, 3 ≤ degreeOn G (H.erase s) v) : Success G H.card :=
  (zeroPass G H s hs (rigid G H q low) mn).finish hs z hz sz (H12Bare.count_le G H low)

/-- Arbitrary high cardinality. No port, rank table or cut witness is
    supplied. Every high edge paid is an explicit restriction here. -/
theorem paid (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : H.card+1 ≤ triangleValueCount G)
    (low : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (mn : ∀ v ∈ H.erase s, 3 ≤ degreeOn G H v)
    (edge : Paid G H) (one : AtMostOne G H s) : Success G H.card := by
  let A : Core G := ⟨H,s,hs,mn,rigid G H q low⟩
  exact (A.paidPass edge one).finish hs z hz sz (H12Bare.count_le G H low)

/-- No supported-edge assumption. Here the cubic count is taken on the
    rank-preserving restriction, not on a graph selected by the caller. -/
theorem trimmed (G : Graph n) (H : Finset (Fin n)) (s z : Fin n)
    (hs : s ∈ H) (hz : z ∉ H) (sz : G.adj s z = true)
    (q : H.card+1 ≤ triangleValueCount G)
    (low : ∀ v, v ∉ H → G.trianglesAt v = 0)
    (hi : ∀ v ∈ H.erase s, G.trianglesAt v ≠ 1)
    (one : AtMostOne (restrict G H) H s) : Success G H.card := by
  have A := rigid G H q low
  have mn (v) (vk : v ∈ H.erase s) : 3 ≤ degreeOn (restrict G H) H v :=
    A.restrictTo.minThree v (Finset.mem_erase.mp vk).2
      (fun e => hi v vk ((H12Trim.rank G H A.sup v).symm.trans e))
  have eq := H12Trim.spectrum G H A.sup
  have cap := H12Bare.count_le G H low
  let C : Core (restrict G H) := ⟨H,s,hs,mn,A.restrictTo⟩
  apply fromRestriction G H cap
  exact (C.paidPass (H12Trim.supportedEdges G H) one).finish hs z hz
    ((H12Trim.external G H hz s).trans sz) (eq.le.trans cap)

#print axioms Formal384b.HubPath.Core.fragileCubic
#print axioms Formal384b.HubPath.zero
#print axioms Formal384b.HubPath.paid
#print axioms Formal384b.HubPath.trimmed
end Formal384b.HubPath
