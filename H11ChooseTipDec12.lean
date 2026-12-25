module

public import H11CarriersDec12

@[expose] public section

namespace Formal384b.H11Carry
open H11SinglePendant H11Rank H11Reserve
variable {n : Nat} {G : Graph n}

theorem someTip (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) : ∃ a, Tip G a := by
  by_contra no
  have none : NoOrdinary G := by
    intro x a y hx da xa xy ay
    by_contra hi
    exact no ⟨a,x,y,da,hx,by omega,(G.symm _ _).trans xa,ay,xy⟩
  exact bad (nativeNoOrdinary G q h none).2

structure Choice (G : Graph n) where
  q : triangleValueCount G = 13
  h : G.highCount = 11
  a : Fin n
  b : Fin n
  t : Fin n
  ear : EarAt G t a b
  highCap : ∀ x ∈ actualHigh G,
    G.trianglesAt x ≤ edgeCount G (nbr G (actualHigh G) x) + 2
  offCap : ∀ x ∈ actualHigh G, x ≠ a → x ≠ b →
    G.trianglesAt x ≤ edgeCount G (nbr G (actualHigh G) x) + 1

theorem Pack.pick (P : Pack G)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (some : ∃ a, Tip G a) :
    ∃ t a b, EarAt G t a b ∧
      ∀ x ∈ actualHigh G, x ≠ a → x ≠ b → degreeOn G P.C x ≤ 1 := by
  let R := repeatHigh G P.C 2
  have sum := (contactBudget G P.C bad P.two P.ind).1
  have small : R.card ≤ 1 := by unfold R; omega
  by_cases h : R.Nonempty
  · obtain ⟨s,sr⟩ := h
    have many := (Finset.mem_filter.mp sr).2
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp many
    obtain ⟨uc,su⟩ := Finset.mem_filter.mp hu
    obtain ⟨vc,sv⟩ := Finset.mem_filter.mp hv
    have tip : ∃ t, Tip G t ∧ G.adj t s = true := by
      by_cases tu : Tip G u
      · exact ⟨u,tu,(G.symm _ _).trans su⟩
      have tv : Tip G v := by
        by_contra no
        exact ne (P.atMost u uc v vc tu no)
      exact ⟨v,tv,(G.symm _ _).trans sv⟩
    obtain ⟨t,⟨a,b,ear⟩,ts⟩ := tip
    refine ⟨t,a,b,ear,?_⟩
    intro x xh xa xb
    by_contra over
    have xr := contactMem G P.C x ((memHigh G x).mp xh) 2 (by decide) (by omega)
    have eq : x = s := by
      by_contra ne
      have lt : 1 < R.card := Finset.one_lt_card.mpr ⟨x,xr,s,sr,ne⟩
      omega
    exact (ear.ends _ ts).elim (fun e => xa (eq.trans e)) (fun e => xb (eq.trans e))
  obtain ⟨t,a,b,ear⟩ := some
  refine ⟨t,a,b,ear,?_⟩
  intro x xh _ _
  by_contra over
  exact h ⟨x,contactMem G P.C x ((memHigh G x).mp xh) 2 (by decide) (by omega)⟩

theorem choose (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) : Nonempty (Choice G) := by
  obtain ⟨P⟩ := pack G bad
  have zero := (contactBudget G P.C bad P.two P.ind).2.1
  obtain ⟨t,a,b,ear,off⟩ := P.pick bad (someTip G q h bad)
  refine ⟨⟨q,h,a,b,t,ear,?_,?_⟩⟩
  · intro x xh
    have high : degreeOn G P.C x ≤ 2 := by
      by_contra many
      have pos := Finset.card_pos.mpr
        ⟨x,contactMem G P.C x ((memHigh G x).mp xh) 3 (by decide) (by omega)⟩
      omega
    exact (rankCharge G P.C P.cover P.two x xh).trans (Nat.add_le_add_left high _)
  · intro x xh xa xb
    exact (rankCharge G P.C P.cover P.two x xh).trans (Nat.add_le_add_left (off x xh xa xb) _)

#print axioms Pack.pick
#print axioms choose
end Formal384b.H11Carry
