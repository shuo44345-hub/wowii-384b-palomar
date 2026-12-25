module

public import H12TwoGeometry

@[expose] public section

namespace Formal384b.H12Two.Twin
open H11Rank (degreeOn degreeProduct)
variable {n : Nat} {G : Graph n} {A : Physical G}

theorem big (T : Twin A) (v : Fin n) (vu : v ∈ T.U) : 4 ≤ G.trianglesAt v := by
  obtain ⟨vy,vx,vs,vh⟩ := (T.mem v).mp vu
  have h := A.lower v (Finset.mem_erase.mpr ⟨vs,vh⟩)
  have n2 : G.trianglesAt v ≠ 2 := fun e =>
    vx (A.inj vh (Finset.mem_erase.mp T.xh).2 (e.trans T.rx.symm))
  have n3 : G.trianglesAt v ≠ 3 := fun e =>
    vy (A.inj vh (Finset.mem_erase.mp T.yh).2 (e.trans T.ry.symm))
  omega

theorem fourFloor (T : Twin A) (v : Fin n) (vu : v ∈ T.U) :
    4 ≤ weight G A.s T.U T.P T.R v := by
  obtain ⟨_,_,vs,vh⟩ := (T.mem v).mp vu
  rw [T.degreeEq _ vu]
  have h := Finset.mem_erase.mpr ⟨vs,vh⟩
  have bound := A.floor v h
  have b := T.big v vu
  by_contra small
  have eq : degreeOn G A.H v = 3 := by omega
  have c := A.cubicRank v h eq
  omega

theorem countFour (T : Twin A) :
    (T.U.filter (fun v => weight G A.s T.U T.P T.R v = 4)).card ≤ 3 := by
  let Q := T.U.filter (fun v => weight G A.s T.U T.P T.R v = 4)
  have into : Q.image G.trianglesAt ⊆ ({4,5,6} : Finset Nat) := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨vu,eq⟩ := Finset.mem_filter.mp hv
    have vh := T.sub vu
    have lo := T.big v vu
    have hi := degreeProduct G A.H v vh (A.sup v vh)
    rw [← T.degreeEq _ vu,eq] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have inj : Set.InjOn G.trianglesAt (↑Q : Set (Fin n)) := by
    intro i hi j hj same
    exact A.inj (T.sub (Finset.mem_filter.mp hi).1) (T.sub (Finset.mem_filter.mp hj).1) same
  have card := Finset.card_le_card into
  rw [Finset.card_image_of_injOn inj] at card
  exact card.trans (by decide)

def frame (T : Twin A) : Frame G where
  s := A.s
  U := T.U
  P := T.P
  R := T.R
  nine := T.nine
  twoP := T.twoP
  twoR := T.twoR
  ps := T.ps
  rs := T.rs
  distinct := T.different
  pGuard := by
    intro p hp q hq ne
    have eq := T.pCount p hp q hq ne
    have last : (G.adj q A.s).toNat ≤ 1 := by cases G.adj q A.s <;> decide
    omega
  pOne := by
    intro p hp q hq ne edge
    have eq := T.pCount p hp q hq ne
    rw [edge] at eq
    change _ + 1 = 2 at eq
    omega
  rGuard := T.rEdges
  floor := T.fourFloor
  scarce := T.countFour

#print axioms Formal384b.H12Two.Twin.big
#print axioms Formal384b.H12Two.Twin.countFour
#print axioms Formal384b.H12Two.Twin.frame
end Formal384b.H12Two.Twin
