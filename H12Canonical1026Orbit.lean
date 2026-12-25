module

public import H12LexMinMatrix
public import H12Profile1026VerifiedSource

@[expose] public section

namespace H12Profile1026Emitter

def color1026 (x : V) : Nat := if x.val < 3 then x.val else if x.val < 5 then 3 else 4
def site (r j : Nat) : V := (compareSites r)[j]?.getD 0

private theorem beforeEq (w : Nat → Bool) (r j : Nat) (hb : before w r j = true) :
    ∀ k, k < j → w (u r k) = w (v r k) := by
  induction j with
  | zero => exact fun k hk => False.elim (Nat.not_lt_zero k hk)
  | succ j ih =>
    have b := Bool.and_eq_true_iff.mp hb
    intro k hk
    by_cases lt : k < j
    · exact ih b.1 k lt
    · have kj : k = j := by omega
      subst k
      exact eq_of_beq b.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem siteInfo : ∀ r : Fin 16, ∀ j : Fin 7,
    2 ≤ (swapAt r.val).1 ∧ (swapAt r.val).1 < (swapAt r.val).2 ∧
    color1026 (swapAt r.val).1 = color1026 (swapAt r.val).2 ∧
    2 ≤ site r.val j.val ∧ site r.val j.val ≠ (swapAt r.val).1 ∧
    site r.val j.val ≠ (swapAt r.val).2 ∧
    ∀ y : V, 2 ≤ y → y < site r.val j.val → y ≠ (swapAt r.val).1 →
      y ≠ (swapAt r.val).2 → ∃ k : Fin 7, k.val < j.val ∧ site r.val k.val = y := by
  decide

theorem toPhysicalCanonical (G : V → V → Bool)
    (ordered : H12LexMinMatrix.canonical G color1026)
    (w : Nat → Bool) (edges : ∀ x y : V, x ≠ y → w (eid x y) = G x y) :
    canonical w := by
  intro r hr j hj hb ha
  obtain ⟨lo,pq,colors,low,xp,xq,earlier⟩ := siteInfo ⟨r,hr⟩ ⟨j,hj⟩
  change w (eid (site r j) (swapAt r).1) = true at ha
  change w (eid (site r j) (swapAt r).2) = true
  rw [edges _ _ xp] at ha
  rw [edges _ _ xq]
  refine ordered _ _ lo pq colors _ low xp xq ?_ ha
  intro y hy less yp yq
  obtain ⟨k,lt,eq⟩ := earlier y hy less yp yq
  have equal := beforeEq w r j hb k.val lt
  change w (eid (site r k.val) (swapAt r).1) = w (eid (site r k.val) (swapAt r).2) at equal
  change site r k.val = y at eq
  rw [eq,edges _ _ yp,edges _ _ yq] at equal
  exact equal

theorem degreePull (G : V → V → Bool) (σ : Equiv.Perm V) (x : V) :
    degree (H12LexMinMatrix.pull G σ) x = degree G (σ x) := by
  unfold degree
  apply Finset.card_equiv σ
  intro y
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
    have ne := (Finset.mem_erase.mp ha).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun eq => ne (σ.injective eq),Finset.mem_univ _⟩,hb⟩
  · intro h
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
    have ne := (Finset.mem_erase.mp ha).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun eq => ne (congrArg σ eq),Finset.mem_univ _⟩,hb⟩

theorem preserveRoles1026 (G : V → V → Bool) (σ : Equiv.Perm V)
    (hs : H12LexMinMatrix.stable color1026 σ)
    (h0 : nbr G 0 = [1,2,3,4]) (h1 : nbr G 1 = [0,3,4]) :
    σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧
      nbr (H12LexMinMatrix.pull G σ) 0 = [1,2,3,4] ∧
      nbr (H12LexMinMatrix.pull G σ) 1 = [0,3,4] := by
  have fix : ∀ i j : V, color1026 i = color1026 j → j.val < 3 → i = j := by decide
  have same : ∀ i j : V, color1026 i = color1026 j →
      (i ∈ ([1,2,3,4] : List V) ↔ j ∈ ([1,2,3,4] : List V)) ∧
      (i ∈ ([0,3,4] : List V) ↔ j ∈ ([0,3,4] : List V)) := by decide
  have f0 := fix _ 0 (hs 0) (by decide)
  have f1 := fix _ 1 (hs 1) (by decide)
  have bn (a x : V) : G a x = true ↔ x ∈ nbr G a := by simp [nbr,vs]
  refine ⟨f0,f1,fix _ 2 (hs 2) (by decide),?_,?_⟩
  · have eq : H12LexMinMatrix.pull G σ 0 = G 0 := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [H12LexMinMatrix.pull,f0,bn,bn,h0]
      exact (same _ x (hs x)).1
    simpa only [nbr,eq] using h0
  · have eq : H12LexMinMatrix.pull G σ 1 = G 1 := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [H12LexMinMatrix.pull,f1,bn,bn,h1]
      exact (same _ x (hs x)).2
    simpa only [nbr,eq] using h1

theorem normalizeIncidences1026 (G : V → V → Bool) (sym : ∀ i j, G i j = G j i)
    (h0 : nbr G 0 = [1,2,3,4]) (h1 : nbr G 1 = [0,3,4]) :
    ∃ σ : Equiv.Perm V, H12LexMinMatrix.stable color1026 σ ∧
      σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧
      nbr (H12LexMinMatrix.pull G σ) 0 = [1,2,3,4] ∧
      nbr (H12LexMinMatrix.pull G σ) 1 = [0,3,4] ∧
      (∀ x, degree (H12LexMinMatrix.pull G σ) x = degree G (σ x)) ∧
      (∀ w, (∀ x y : V, x ≠ y → w (eid x y) = H12LexMinMatrix.pull G σ x y) →
       canonical w) := by
  obtain ⟨σ,hs,order⟩ := H12LexMinMatrix.canonicalRepresentative G sym color1026
  obtain ⟨f0,f1,f2,r0,r1⟩ := preserveRoles1026 G σ hs h0 h1
  exact ⟨σ,hs,f0,f1,f2,r0,r1,degreePull G σ,toPhysicalCanonical _ order⟩

#print axioms H12Profile1026Emitter.normalizeIncidences1026
end H12Profile1026Emitter
