module

public import Q13AllSevenDefsDec12
public import Q13K7OutsideA32Dec12

@[expose] public section
namespace Formal384b.Q13AllSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
def low_128 : LowJob := (K7Outside.extra_128,[1663473,1769913,1769313,0,1771215,0,0,0,1770615,0,0,0,0,0,0,0,2197443,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2199121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_128 : valid low_128 = true := by decide +kernel
#print axioms low_checked_128
def low_129 : LowJob := (K7Outside.extra_129,[1669113,1779993,1875033,0,1781295,0,0,0,1876335,0,0,0,0,0,0,0,2303283,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2304961,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_129 : valid low_129 = true := by decide +kernel
#print axioms low_checked_129
def low_130 : LowJob := (K7Outside.extra_130,[1674153,1785033,1890297,0,1787821,0,0,0,2157129,0,0,0,0,0,0,0,2157123,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1891729,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_130 : valid low_130 = true := by decide +kernel
#print axioms low_checked_130
def low_131 : LowJob := (K7Outside.extra_131,[1679193,1790073,1895337,0,2031153,0,0,0,2202489,0,0,0,0,0,0,0,2202483,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2414311,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_131 : valid low_131 = true := by decide +kernel
#print axioms low_checked_131
end Formal384b.Q13AllSeven
