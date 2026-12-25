module

public import HSmallElevenInputDec12
public import Q13NineClosedDec12
public import HSmallClosedDec12

@[expose] public section

/-! Six omitted vertices at q=11 from the already proved nine-site law.
The induced graph on all nine high vertices is used, with no new tables. -/
namespace Formal384b.ElevenReuse
open H11SinglePendant (actualHigh actualHighCard)
open H11Rank (degreeOn)
open H11Carry (pack)
open OddBonus (Case extra Good)
open Q13Nine (I pull Corr choice_of_labels degree_transfer)
variable {n : Nat}
set_option maxHeartbeats 320000

theorem tightEleven (G : Graph n) (q : triangleValueCount G = 11)
    (tight : triangleValueCount G = G.highCount + 2) (paid : FreeEar.Paid G) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  by_contra bad
  obtain ⟨P⟩ := pack G bad
  have C : Case G P := ⟨bad,paid,tight⟩
  have size : (actualHigh G).card = 9 := by rw [actualHighCard]; omega
  obtain ⟨f,sites⟩ := choice_of_labels (actualHigh G) size
  obtain ⟨K,three,pay⟩ := Q13NineClosed.nine _ _ (input C sites)
  have sub : K.image f ⊆ actualHigh G := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact high sites i
  have count : (K.image f).card = 3 := by
    rw [Finset.card_image_of_injective _ f.injective,three]
  apply C.small sub (by omega)
  intro x xh out
  obtain ⟨i,_,rfl⟩ := (sites x).mp xh
  have ik : i ∉ K := fun hi => out (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  have corr : Corr f K (K.image f) := fun _ => Finset.mem_image
  rw [← degree_transfer G f corr i]
  have req := request C sites i
  have got := pay i ik
  omega

theorem original (G : Graph n) (con : Connected G) (q : triangleValueCount G = 11) :
    gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  apply FreeEar.reduce G con (by omega)
  intro J same tight paid
  exact tightEleven J (same.trans q) tight paid

theorem eleven (n : Nat) (_ord : 2 < n) (G : Graph n) (con : Connected G)
    (q : triangleValueCount G = 11) : gammaTwo G ≤ n - 6 := by
  have le := original G con q
  rw [q] at le
  exact le

theorem through_eleven (G : Graph n) (ord : 2 < n) (con : Connected G)
    (q : triangleValueCount G ≤ 11) : gammaTwo G ≤ n - (triangleValueCount G+1)/2 := by
  by_cases h : triangleValueCount G = 11
  · exact original G con h
  exact SmallSpectrum.through_ten G ord con (by omega)

#check eleven
#check original
#print axioms tightEleven
#print axioms original
#print axioms eleven
#print axioms through_eleven
end Formal384b.ElevenReuse
