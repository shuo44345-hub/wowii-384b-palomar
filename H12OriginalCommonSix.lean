module

public import H12CommonSix
public import H12PhysicalFiveLift
public import H12ZeroCubicFiniteTransfer

@[expose] public section

namespace Formal384b.H12OriginalCommonSix
open H12Profile1026Emitter (V degree)

theorem countTransfer {n : Nat} (A : Finset (Fin n)) (r : V ↪ Fin n)
    (all : ∀ x, x ∈ A ↔ ∃ i, r i = x)
    (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => p (r i))).card = (A.filter p).card := by
  apply Finset.card_bij (fun i _ => r i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(all _).mpr ⟨i,rfl⟩,(Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => r.injective h
  · intro x hx
    obtain ⟨ax,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (all _).mp ax
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,px⟩,rfl⟩

theorem degreeTransfer {n : Nat} (G : Graph n) (A : Finset (Fin n))
    (r : V ↪ Fin n) (all : ∀ x, x ∈ A ↔ ∃ i, r i = x) (x : V) :
    degree (fun i j => G.adj (r i) (r j)) x =
    (A.filter (fun y => G.adj (r x) y = true)).card := by
  have e : ((Finset.univ : Finset V).erase x).filter
      (fun y => G.adj (r x) (r y) = true) =
      Finset.univ.filter (fun y => G.adj (r x) (r y) = true) := by
    ext y
    by_cases h : y = x
    · subst y; simp [G.loopless]
    · simp [h]
  unfold degree
  rw [e]
  exact countTransfer A r all (fun y => G.adj (r x) y = true)

/-- Original-project conclusion via an actual LRAT cone: all labels
    are built here from the physical high set. There is no CNF oracle,
    role order, pre-existing labeling, or auxiliary-witness hypothesis. -/
theorem sevenByCore {n : Nat} (G : Graph n) (H : Finset (Fin n)) (s z a b : Fin n)
    (hs : s ∈ H) (twelve : H.card = 12) (hz : z ∉ H)
    (sz : G.adj s z = true) (ha : a ∈ H.erase s) (hb : b ∈ H.erase s)
    (sa : G.adj s a = true) (sb : G.adj s b = true) (ab : G.adj a b = true)
    (mn : ∀ x ∈ H.erase s, 3 ≤ ((H.erase s).filter (fun y => G.adj x y = true)).card)
    (six : 6 ≤ ((H.erase s).filter (fun y => G.adj a y = true ∧ G.adj b y = true)).card) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  have ne : a ≠ b := by
    intro e
    subst b
    rw [G.loopless] at ab
    contradiction
  have eleven : (H.erase s).card = 11 := by
    rw [Finset.card_erase_of_mem hs,twelve]
  obtain ⟨r,r0,r1,all⟩ := H12PhysicalFiveLift.pinnedEnumeration
    (H.erase s) eleven a b ha hb ne
  let E := fun i j : V => G.adj (r i) (r j)
  have edge : E 0 1 = true := by simpa only [E,r0,r1] using ab
  have low : ∀ i, 3 ≤ degree E i := by
    intro i
    rw [degreeTransfer G (H.erase s) r all]
    exact mn (r i) ((all _).mpr ⟨i,rfl⟩)
  have high : 6 ≤ (H12CommonSix.common E).card := by
    have c := countTransfer (H.erase s) r all (fun y => G.adj a y = true ∧ G.adj b y = true)
    unfold H12CommonSix.common E
    rw [r0,r1,c]
    exact six
  have keep := H12CommonSix.sixTrueKeeper E (fun i j => G.symm _ _) (fun i => G.loopless _)
    edge low high
  obtain ⟨D,dc,sub,hit,covered⟩ :=
    H12PhysicalFiveLift.actualFive G.adj (H.erase s) r all keep
  have buddy : ∃ t ∈ D, G.adj s t = true := by
    rcases hit with h | h
    · exact ⟨r 0,h,by rw [r0]; exact sa⟩
    · exact ⟨r 1,h,by rw [r1]; exact sb⟩
  exact H12ZeroCubicFiniteTransferDec12.sevenFromActualFive G H D s z
    hs twelve hz sz dc sub buddy covered

#print axioms Formal384b.H12OriginalCommonSix.sevenByCore
end Formal384b.H12OriginalCommonSix
