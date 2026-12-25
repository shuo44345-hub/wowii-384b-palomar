module

public import Q13AllSevenDefsDec12
public import Q13K7OutsideA25Dec12

@[expose] public section
namespace Formal384b.Q13AllSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
def low_100 : LowJob := (K7Outside.extra_100,[1044153,1129833,1209777,0,1209681,0,0,0,2010969,0,0,0,0,0,0,0,2188083,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2188801,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_100 : valid low_100 = true := by decide +kernel
#print axioms low_checked_100
def low_101 : LowJob := (K7Outside.extra_101,[1049193,1134873,1295433,0,1295319,0,0,0,1137361,0,0,0,0,0,0,0,1297921,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1297807,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_101 : valid low_101 = true := by decide +kernel
#print axioms low_checked_101
def low_102 : LowJob := (K7Outside.extra_102,[1054233,1139913,1300473,0,1375959,0,0,0,1776973,0,0,0,0,0,0,0,1872013,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2217871,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_102 : valid low_102 = true := by decide +kernel
#print axioms low_checked_102
def low_103 : LowJob := (K7Outside.extra_103,[1059273,1144953,1381113,0,1380999,0,0,0,2016009,0,0,0,0,0,0,0,2288187,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2288305,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
theorem low_checked_103 : valid low_103 = true := by decide +kernel
#print axioms low_checked_103
end Formal384b.Q13AllSeven
