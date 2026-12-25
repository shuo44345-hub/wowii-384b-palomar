module

public import HAnyPaid

@[expose] public section

namespace Formal384b.HubPath
open H11SinglePendant (actualHigh actualHighCard memHigh degreeLower)
open H12Two (edgeNe)
open H12Trim (restrict)
open H11Rank (degreeOn)
variable {n : Nat}

theorem crossing (G : Graph n) (con : Connected G) (high : 0 < G.highCount)
    (q : G.highCount+1 ≤ triangleValueCount G) :
    ∃ s z, 3 ≤ G.degree s ∧ G.degree z ≤ 2 ∧ G.adj s z = true := by
  let H := actualHigh G
  have count : H.card = G.highCount := actualHighCard G
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  have existsLow : ∃ z, z ∉ H := by
    by_contra none
    have eq : H = Finset.univ := by
      ext v
      exact iff_of_true (by by_contra no; exact none ⟨v,no⟩) (Finset.mem_univ v)
    have bound := triangleValueCount_le G
    rw [eq,Finset.card_univ,Fintype.card_fin] at count
    omega
  obtain ⟨z,hz⟩ := existsLow
  by_contra none
  have closed (u) (hu : u ∈ H) (v) (e : G.adj u v = true) : v ∈ H := by
    by_contra off
    have low : G.degree v ≤ 2 := by
      change v ∉ actualHigh G at off
      rw [memHigh] at off
      omega
    exact none ⟨u,v,(memHigh G u).mp hu,low,e⟩
  have stay (u v) (path : Reach G u v) : u ∈ H → v ∈ H := by
    induction path with
    | refl => exact id
    | step _ edge ih => exact fun hu => closed _ (ih hu) _ edge
  exact hz (stay a z (con a z) ha)

/-- A genuine leaf, all remaining vertices other than its neighbor
    high, full spectrum, every non-leaf edge supported, and at most one
    cubic neighbor of the leaf's neighbor. No order bound. -/
theorem leaf (G : Graph n) (s z : Fin n) (q : triangleValueCount G = n)
    (tip : G.degree z = 1) (sz : G.adj s z = true)
    (many : ∀ x, x ≠ z → x ≠ s → 3 ≤ G.degree x)
    (paidEdge : ∀ u, u ≠ z → ∀ v, v ≠ z → G.adj u v = true →
      ∃ w, G.adj u w = true ∧ G.adj v w = true)
    (one : ∀ u v, G.adj s u = true → G.adj s v = true →
      G.degree u = 3 → G.degree v = 3 → u = v) : Success G (n-1) := by
  let H := (Finset.univ : Finset (Fin n)).erase z
  have hs : s ∈ H := Finset.mem_erase.mpr ⟨edgeNe G sz,Finset.mem_univ _⟩
  have hz : z ∉ H := Finset.notMem_erase _ _
  have eq : H.card = n-1 := by simp [H]
  have off (v : Fin n) (h : v ∉ H) : v = z := by simpa [H] using h
  have low (v : Fin n) (h : v ∉ H) : G.trianglesAt v = 0 := by
    have bound := G.two_mul_trianglesAt_le_degree_product v
    have d : G.degree v = 1 := (congrArg G.degree (off v h)).trans tip
    rw [d] at bound
    omega
  have unique (x y) (xz : G.adj x z = true) (yz : G.adj y z = true) : x = y := by
    by_contra diff
    have pair : ({x,y} : Finset (Fin n)).card = 2 := by simp [diff]
    have two : 2 ≤ G.degree z := by
      rw [← pair]
      apply degreeLower
      intro t ht
      rcases (show t = x ∨ t = y by simpa using ht) with rfl | rfl
      · exact (G.symm _ _).trans xz
      · exact (G.symm _ _).trans yz
    omega
  have deg (v) (vk : v ∈ H.erase s) : degreeOn G H v = G.degree v := by
    apply H12Bare.internal_degree
    intro y vy
    by_contra out
    rw [off y out] at vy
    exact (Finset.mem_erase.mp vk).1 (unique v s vy sz)
  have pos := z.isLt
  rw [← eq]
  apply paid G H s z hs hz sz (by omega) low
  · intro v vk
    rw [deg v vk]
    obtain ⟨vs,vh⟩ := Finset.mem_erase.mp vk
    exact many v (Finset.mem_erase.mp vh).1 vs
  · intro u uh v vh uv
    obtain ⟨w,uw,vw⟩ := paidEdge u (Finset.mem_erase.mp uh).1 v (Finset.mem_erase.mp vh).1 uv
    have wh : w ∈ H := by
      by_contra out
      rw [off w out] at uw vw
      exact edgeNe G uv (unique u v uw vw)
    exact ⟨w,wh,uw,vw⟩
  intro e ce v cv
  exact one v e cv.2.1 ce.2.1 ((deg v cv.1).symm.trans cv.2.2) ((deg e ce.1).symm.trans ce.2.2)

def StrongGate (G : Graph n) (s : Fin n) : Prop :=
  (∀ v ∈ (actualHigh G).erase s, G.trianglesAt v ≠ 1) ∧
  AtMostOne (restrict G (actualHigh G)) (actualHigh G) s

theorem oneGate (G : Graph n) (s z : Fin n) (hs : 3 ≤ G.degree s)
    (hz : G.degree z ≤ 2) (sz : G.adj s z = true)
    (q : G.highCount+1 ≤ triangleValueCount G)
    (low : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (gate : StrongGate G s) : Success G G.highCount := by
  have off (v) (h : v ∉ actualHigh G) : G.degree v ≤ 2 := by
    rw [memHigh] at h
    omega
  have zoff : z ∉ actualHigh G := by rw [memHigh]; omega
  rw [← actualHighCard]
  exact trimmed G (actualHigh G) s z ((memHigh G _).mpr hs) zoff sz
    (by rw [actualHighCard]; exact q) (fun v hv => low v (off v hv)) gate.1 gate.2

/-- Any actual remaining obstruction either has a rank-one high site
    with no low neighbor, or a usable contact with two supported cubics. -/
theorem dichotomy (G : Graph n) (con : Connected G) (high : 0 < G.highCount)
    (q : G.highCount+1 ≤ triangleValueCount G)
    (low : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (bad : ¬ Success G G.highCount) :
    (∃ x, 3 ≤ G.degree x ∧ G.trianglesAt x = 1 ∧
      ∀ y, G.adj x y = true → 3 ≤ G.degree y) ∨
    (∃ s z, 3 ≤ G.degree s ∧ G.degree z ≤ 2 ∧ G.adj s z = true ∧
      (∀ v ∈ (actualHigh G).erase s, G.trianglesAt v ≠ 1) ∧
      ¬ AtMostOne (restrict G (actualHigh G)) (actualHigh G) s) := by
  by_cases first : ∃ x, 3 ≤ G.degree x ∧ G.trianglesAt x = 1
  · obtain ⟨x,xh,one⟩ := first
    by_cases contact : ∃ z, G.degree z ≤ 2 ∧ G.adj x z = true
    · obtain ⟨z,hz,xz⟩ := contact
      have R := rigid G (actualHigh G) (by rw [actualHighCard]; exact q)
        (fun v hv => low v (by rw [memHigh] at hv; omega))
      have hi (v) (vk : v ∈ (actualHigh G).erase x) : G.trianglesAt v ≠ 1 :=
        fun h => (Finset.mem_erase.mp vk).1
          (R.inj (Finset.mem_erase.mp vk).2 ((memHigh G x).mpr xh) (h.trans one.symm))
      exact Or.inr ⟨x,z,xh,hz,xz,hi,fun g => bad (oneGate G x z xh hz xz q low ⟨hi,g⟩)⟩
    left
    refine ⟨x,xh,one,?_⟩
    intro y xy
    by_contra small
    exact contact ⟨y,by omega,xy⟩
  obtain ⟨s,z,hs,hz,sz⟩ := crossing G con high q
  have hi (v) (vk : v ∈ (actualHigh G).erase s) : G.trianglesAt v ≠ 1 :=
    fun h => first ⟨v,(memHigh G _).mp (Finset.mem_erase.mp vk).2,h⟩
  exact Or.inr ⟨s,z,hs,hz,sz,hi,fun g => bad (oneGate G s z hs hz sz q low ⟨hi,g⟩)⟩

#print axioms Formal384b.HubPath.leaf
#print axioms Formal384b.HubPath.oneGate
#print axioms Formal384b.HubPath.dichotomy
end Formal384b.HubPath
