module

public import HAnyEarFinalDec12
public import H11ShortLowDec12
public import H11RootChoiceDec12
public import HAnyAll

@[expose] public section

namespace Formal384b.FreeEar
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H11Reserve (independentLow touches triangleDegree shortParity)
set_option maxHeartbeats 200000
variable {n : Nat}

theorem plentiful (G : Graph n) (large : triangleValueCount G ≤ G.highCount) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  have empty : touches G ∅ = ∅ := by simp [touches]
  apply (independentLow G ∅ (by simp) (by simp) _).2
  rw [empty,Finset.card_empty]
  omega

/-- All low-positive triangles, including triangles with two or three
low ends. No connectivity or uniqueness of the roots is required. -/
theorem positive (G : Graph n) (q : triangleValueCount G = G.highCount + 1)
    (rank : ∀ v ∈ actualHigh G, 2 ≤ G.trianglesAt v) (a : Fin n)
    (low : G.degree a ≤ 2) (nz : G.trianglesAt a ≠ 0) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  let L := (List.finRange n).flatMap fun x =>
    (List.finRange n).filter fun y =>
      decide (x.val < y.val) && G.adj a x && G.adj a y && G.adj x y
  change L.length ≠ 0 at nz
  have member : ∃ b, b ∈ L := by
    cases e : L with
    | nil => rw [e] at nz; exact False.elim (nz rfl)
    | cons b bs => exact ⟨b,by simp⟩
  obtain ⟨b,hb⟩ := member
  obtain ⟨x,_,filt⟩ := List.mem_flatMap.mp hb
  have edges := (List.mem_filter.mp filt).2
  simp only [Bool.and_eq_true] at edges
  obtain ⟨⟨⟨_,ax⟩,ab⟩,xb⟩ := edges
  have xa := (G.symm _ _).trans ax
  have lower := triangleDegree G x a b xa xb ab
  have dt : G.degree a = 2 := by omega
  by_contra bad
  have high (v : Fin n) (av : G.adj a v = true) : 3 ≤ G.degree v := by
    by_contra small
    have sat := (shortParity G bad a ⟨dt,v,av,by omega⟩).1
    omega
  exact bad (ordinary (t := a) (x := x) (y := b) G q rank ⟨dt,high x ax,high b ab,ax,ab,xb⟩)

/-- This fills the positive-low case not covered by the zero-low hub
theorem. No assumption about the location of the low vertices remains. -/
theorem one_more (G : Graph n) (con : Connected G) (high : 0 < G.highCount)
    (q : triangleValueCount G = G.highCount + 1)
    (rank : ∀ v ∈ actualHigh G, 2 ≤ G.trianglesAt v) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  by_cases zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0
  · have gate : ∀ v, 3 ≤ G.degree v → G.trianglesAt v = 1 →
        ∃ z, G.degree z ≤ 2 ∧ G.adj v z = true := by
      intro v hv one
      have strong := rank v ((memHigh G _).mpr hv)
      omega
    exact (HubPath.connected G con high q.ge zero gate).2.2
  have witness : ∃ a, G.degree a ≤ 2 ∧ G.trianglesAt a ≠ 0 := by
    by_contra fail
    exact zero (fun a low => by by_contra nz; exact fail ⟨a,low,nz⟩)
  obtain ⟨a,low,nz⟩ := witness
  exact positive G q rank a low nz

#print axioms plentiful
#print axioms positive
#print axioms one_more
end Formal384b.FreeEar
