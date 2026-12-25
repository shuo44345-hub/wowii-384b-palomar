module

public import H12TwoPhysical
public import H12TwoFrame

@[expose] public section

namespace Formal384b.H12Two.Twin
open H11Rank (degreeOn degreeProduct)
variable {n : Nat} {G : Graph n} {A : Physical G}

def U (T : Twin A) := ((A.H.erase A.s).erase T.x).erase T.y
def P (T : Twin A) := neigh G T.x T.U
def R (T : Twin A) := neigh G T.y T.U

theorem mem (T : Twin A) (w : Fin n) :
    w ∈ T.U ↔ w ≠ T.y ∧ w ≠ T.x ∧ w ≠ A.s ∧ w ∈ A.H := by
  simp only [U,Finset.mem_erase]

theorem sub (T : Twin A) : T.U ⊆ A.H := fun w h => ((T.mem w).mp h).2.2.2

theorem nine (T : Twin A) : T.U.card = 9 := by
  have ym : T.y ∈ (A.H.erase A.s).erase T.x := Finset.mem_erase.mpr ⟨Ne.symm T.ne,T.yh⟩
  rw [U,Finset.card_erase_of_mem ym,Finset.card_erase_of_mem T.xh,
    Finset.card_erase_of_mem A.hs,A.twelve]

theorem hubOut (T : Twin A) : A.s ∉ T.U := fun h => ((T.mem _).mp h).2.2.1 rfl
theorem xOut (T : Twin A) : T.x ∉ T.U := fun h => ((T.mem _).mp h).2.1 rfl
theorem yOut (T : Twin A) : T.y ∉ T.U := fun h => ((T.mem _).mp h).1 rfl

theorem cover (T : Twin A) : A.H = insert A.s (insert T.x (insert T.y T.U)) := by
  have ym : T.y ∈ (A.H.erase A.s).erase T.x := Finset.mem_erase.mpr ⟨Ne.symm T.ne,T.yh⟩
  rw [U,Finset.insert_erase ym,Finset.insert_erase T.xh,Finset.insert_erase A.hs]

theorem portsX (T : Twin A) : neigh G T.x A.H = insert A.s T.P := by
  have s := (G.symm T.x A.s).trans T.sx
  have h := T.cover
  unfold neigh
  rw [h]
  simp only [Finset.filter_insert,s,G.loopless,T.apart,if_true,Bool.false_eq_true,if_false]
  rfl

theorem portsY (T : Twin A) : neigh G T.y A.H = insert A.s T.R := by
  have s := (G.symm T.y A.s).trans T.sy
  have e := (G.symm T.y T.x).trans T.apart
  unfold neigh
  rw [T.cover]
  simp only [Finset.filter_insert,s,G.loopless,e,if_true,Bool.false_eq_true,if_false]
  rfl

theorem ps (T : Twin A) : T.P ⊆ T.U := Finset.filter_subset _ _
theorem rs (T : Twin A) : T.R ⊆ T.U := Finset.filter_subset _ _

theorem twoP (T : Twin A) : T.P.card = 2 := by
  have c : (neigh G T.x A.H).card = 3 := T.cx
  have out : A.s ∉ T.P := fun h => T.hubOut (T.ps h)
  rw [T.portsX,Finset.card_insert_of_notMem out] at c
  omega

theorem twoR (T : Twin A) : T.R.card = 2 := by
  have c : (neigh G T.y A.H).card = 3 := T.cy
  have out : A.s ∉ T.R := fun h => T.hubOut (T.rs h)
  rw [T.portsY,Finset.card_insert_of_notMem out] at c
  omega

theorem pCount (T : Twin A) (p : Fin n) (hp : p ∈ T.P) (q : Fin n)
    (hq : q ∈ T.P) (pq : p ≠ q) :
    (G.adj p A.s).toNat + (G.adj p q).toNat + (G.adj q A.s).toNat = 2 := by
  have h : T.P = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    · simp [pq,T.twoP]
  have e : neigh G T.x A.H = {A.s,p,q} := by rw [T.portsX,h]
  have u := (T.mem p).mp (T.ps hp)
  have v := (T.mem q).mp (T.ps hq)
  exact (A.triple T.x A.s p q (Finset.mem_erase.mp T.xh).2 e
    (Ne.symm u.2.2.1) (Ne.symm v.2.2.1) pq).symm.trans T.rx

theorem rEdges (T : Twin A) (p : Fin n) (hp : p ∈ T.R) (q : Fin n)
    (hq : q ∈ T.R) (pq : p ≠ q) : G.adj p A.s = true ∧ G.adj p q = true := by
  have rp : p ∈ neigh G T.y A.H := by rw [T.portsY]; exact Finset.mem_insert_of_mem hp
  have rq : q ∈ neigh G T.y A.H := by rw [T.portsY]; exact Finset.mem_insert_of_mem hq
  have rs : A.s ∈ neigh G T.y A.H := by rw [T.portsY]; exact Finset.mem_insert_self _ _
  exact ⟨T.complete p rp A.s rs ((T.mem p).mp (T.rs hp)).2.2.1,T.complete p rp q rq pq⟩

theorem different (T : Twin A) : T.P ≠ T.R := by
  intro e
  obtain ⟨p,q,pq,eq⟩ := Finset.card_eq_two.mp T.twoP
  have hp : p ∈ T.P := by simp [eq]
  have hq : q ∈ T.P := by simp [eq]
  have rp : p ∈ T.R := e ▸ hp
  have rq : q ∈ T.R := e ▸ hq
  obtain ⟨ps,pq'⟩ := T.rEdges p rp q rq pq
  have qs := (T.rEdges q rq p rp (Ne.symm pq)).1
  have count := T.pCount p hp q hq pq
  rw [ps,pq',qs] at count
  contradiction

theorem degreeEq (T : Twin A) (v : Fin n) (vu : v ∈ T.U) :
    weight G A.s T.U T.P T.R v = degreeOn G A.H v := by
  have off : T.x ∉ insert T.y T.U := by simp [T.ne,T.xOut]
  have so : A.s ∉ insert T.x (insert T.y T.U) := by
    simp [edgeNe G T.sx,edgeNe G T.sy,T.hubOut]
  have hp : v ∈ T.P ↔ G.adj v T.x = true := by simp [P,neigh,vu,G.symm T.x v]
  have hr : v ∈ T.R ↔ G.adj v T.y = true := by simp [R,neigh,vu,G.symm T.y v]
  rw [T.cover,degInsert _ _ _ _ so,degInsert _ _ _ _ off,degInsert _ _ _ _ T.yOut]
  simp only [weight,hp,hr]
  cases ex : G.adj v T.x <;> cases ey : G.adj v T.y <;> simp <;> omega

#print axioms Formal384b.H12Two.Twin.pCount
#print axioms Formal384b.H12Two.Twin.rEdges
#print axioms Formal384b.H12Two.Twin.degreeEq
end Formal384b.H12Two.Twin
