module

public import HSmallPassTinyDec12
public import HSmallPass00Dec12
public import HSmallPass01Dec12
public import HSmallPass02Dec12
public import HSmallPass03Dec12
public import HSmallPass04Dec12
public import HSmallPass05Dec12
public import HSmallPass06Dec12
public import HSmallPass07Dec12
public import HSmallPass08Dec12
public import HSmallPass09Dec12
public import HSmallPass10Dec12
public import HSmallPass11Dec12
public import Q13AllSevenReceiptDec12
public import Q13K7AstraAtlasReceiptDec12

@[expose] public section

namespace Formal384b.OddTest
open K7AssemblyData (cat1 cat3 cat5)
open K7Integrated (Covered advance empty_covered savedStage1 savedStage2 savedStage3 savedStage4 savedStage5)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

theorem one : Covered 1 cat1 ∧ Certified 1 cat1 :=
  ⟨advance empty_covered savedStage1 rfl (by decide),ok1x00⟩

theorem three : Covered 3 cat3 ∧ Certified 3 cat3 := by
  have c2 := advance one.1 savedStage2 rfl (by decide)
  exact ⟨advance c2 savedStage3 rfl (by decide),ok3x00⟩

theorem five : Covered 5 cat5 ∧ Certified 5 cat5 := by
  have c4 := advance three.1 savedStage4 rfl (by decide)
  exact ⟨advance c4 savedStage5 rfl (by decide),ok5x00⟩

theorem seven : Covered 7 Q13AllSeven.cat7 ∧ Certified 7 Q13AllSeven.cat7 := by
  have done := (join (join (join ok7x00 (join ok7x01 ok7x02)) (join ok7x03 (join ok7x04 ok7x05))) (join (join ok7x06 (join ok7x07 ok7x08)) (join ok7x09 (join ok7x10 ok7x11))))
  exact ⟨Q13AllSeven.seven_all,done⟩

#print axioms one
#print axioms three
#print axioms five
#print axioms seven
end Formal384b.OddTest
