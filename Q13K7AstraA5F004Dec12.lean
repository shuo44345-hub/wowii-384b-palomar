module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n5_old4 : List Nat := [601,962,986,1562,1010,1568,1592,2402,2593,2737,2743,2857,2749,2859,2865,2977]
theorem pass_n5_old4 : rowOK 4 11 cat5 codes_n5_old4=true := by decide +kernel
#print axioms pass_n5_old4

def codes_n5_old5 : List Nat := [721,1081,1107,1685,1131,1691,2522,2659,1161,2548,1721,2684,1745,2708,2734,3097]
theorem pass_n5_old5 : rowOK 4 12 cat5 codes_n5_old5=true := by decide +kernel
#print axioms pass_n5_old5

def codes_n5_old6 : List Nat := [841,1201,1227,1805,1688,1928,2642,2765,1718,2668,1958,2790,3132,3261,3287,3457]
theorem pass_n5_old6 : rowOK 4 13 cat5 codes_n5_old6=true := by decide +kernel
#print axioms pass_n5_old6

def codes_n5_old7 : List Nat := [961,1321,1802,2042,1808,2048,2762,2882,2713,3004,3246,3366,3252,3372,3499,3619]
theorem pass_n5_old7 : rowOK 4 15 cat5 codes_n5_old7=true := by decide +kernel
#print axioms pass_n5_old7
end Formal384b.K7ImportedRows
