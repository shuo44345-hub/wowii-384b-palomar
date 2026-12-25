module

public import H11NineLimitDec12

@[expose] public section

namespace Formal384b.H11Carry.Choice
open H11SinglePendant H11Rank H11Reserve Q13Nine
variable {n : Nat} {G : Graph n} (C : Choice G)

def B := Finset.univ \ C.F

theorem memB (x : Fin n) : x ∈ C.B ↔ x ∉ C.F := by simp [B]

theorem offset (x : Fin n) (xf : x ∈ C.F) :
    2 ≤ freeDemand G C.F C.U C.A x + degreeOn G C.B x := by
  unfold freeDemand
  by_cases xa : x ∈ C.A
  · rw [if_pos xa,zero_add]
    obtain ⟨_,sa,sb⟩ := Finset.mem_filter.mp xa
    exact Finset.one_lt_card.mpr
      ⟨C.a,Finset.mem_filter.mpr ⟨(C.memB C.a).mpr C.af,sa⟩,
       C.b,Finset.mem_filter.mpr ⟨(C.memB C.b).mpr C.bf,sb⟩,C.ab⟩
  rw [if_neg xa]
  by_cases xu : x ∈ C.U
  · rw [if_pos xu]; omega
  rw [if_neg xu]
  by_cases small : degreeOn G C.F x ≤ 1
  · rw [if_pos small,zero_add]
    have eq : C.F ∪ C.B = Finset.univ := by
      ext y; by_cases yf : y ∈ C.F <;> simp [B,yf]
    have dis : Disjoint C.F C.B := Finset.disjoint_left.mpr
      (fun y yf yb => (C.memB y).mp yb yf)
    have total := (memHigh G x).mp (C.sub xf)
    rw [total_degree,← eq,degreeOn,Finset.filter_union,
      Finset.card_union_of_disjoint (dis.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))] at total
    unfold degreeOn at small ⊢
    omega
  rw [if_neg small]
  have low : 1 ≤ degreeOn G C.B x := by
    apply Finset.card_pos.mpr
    by_contra none
    apply xu
    refine Finset.mem_filter.mpr ⟨xf,?_⟩
    intro y xy
    by_contra miss
    exact none ⟨y,Finset.mem_filter.mpr ⟨(C.memB y).mpr miss,xy⟩⟩
  omega

theorem guardFree (K : Finset (Fin n)) (sub : K ⊆ C.F)
    (x : Fin n) (xf : x ∈ C.F)
    (pay : freeDemand G C.F C.U C.A x ≤ degreeOn G K x) :
    Avoids G (insert C.t (C.F \ K)) x := by
  have total := (C.offset x xf).trans (Nat.add_le_add_right pay (degreeOn G C.B x))
  have dis : Disjoint K C.B := Finset.disjoint_left.mpr
    (fun v vk vb => (C.memB v).mp vb (sub vk))
  have count : 2 ≤ degreeOn G (K ∪ C.B) x := by
    rw [degreeOn,Finset.filter_union,Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact total
  obtain ⟨v,hv,w,hw,ne⟩ := Finset.one_lt_card.mp count
  have outside (y : Fin n) (hy : y ∈ (K ∪ C.B).filter (fun y => G.adj x y = true)) :
      y ∉ insert C.t (C.F \ K) := by
    obtain ⟨yk,xy⟩ := Finset.mem_filter.mp hy
    intro isOut
    rcases Finset.mem_insert.mp isOut with eq | rest
    · rw [eq] at xy
      exact (C.ear.ends x ((G.symm _ _).trans xy)).elim
        (fun e => C.af (e ▸ xf)) (fun e => C.bf (e ▸ xf))
    obtain ⟨yf,no⟩ := Finset.mem_sdiff.mp rest
    exact (Finset.mem_union.mp yk).elim no (fun yb => (C.memB y).mp yb yf)
  exact ⟨v,w,ne,(Finset.mem_filter.mp hv).2,(Finset.mem_filter.mp hw).2,
    outside v hv,outside w hw⟩

include C in
theorem finish (law : NineWideLaw) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7 ∧ gammaTwo G ≤ n-7 := by
  obtain ⟨K,sub,three,pay⟩ := law.free G C.F C.U C.A C.input
  let S := insert C.t (C.F \ K)
  have out : C.t ∉ C.F \ K := fun h => C.tf (Finset.mem_sdiff.mp h).1
  have size : S.card = 7 := by
    unfold S
    rw [Finset.card_insert_of_notMem out,Finset.card_sdiff_of_subset sub,
      C.nine,three]
  apply restrictOmit G S 7 size.ge
  intro x xs
  rcases Finset.mem_insert.mp xs with rfl | rest
  · have ta := C.ear.2.2.2.1
    have tb := C.ear.2.2.2.2.1
    exact ⟨C.a,C.b,C.ab,ta,tb,
      fun h => (Finset.mem_insert.mp h).elim (edgeNe G ta).symm
        (fun a => C.af (Finset.mem_sdiff.mp a).1),
      fun h => (Finset.mem_insert.mp h).elim (edgeNe G tb).symm
        (fun b => C.bf (Finset.mem_sdiff.mp b).1)⟩
  obtain ⟨xf,xk⟩ := Finset.mem_sdiff.mp rest
  exact C.guardFree K sub x xf (pay x xf xk)

#print axioms offset
#print axioms guardFree
#print axioms finish
end Formal384b.H11Carry.Choice
