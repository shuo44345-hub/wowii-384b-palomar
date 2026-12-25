module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n5_old8 : List Nat := [1441,1921,1945,2161,1981,3247,3271,3482,2005,3253,3277,3484,2221,3542,3544,3817]
theorem pass_n5_old8 : rowOK 4 30 cat5 codes_n5_old8=true := by decide +kernel
#print axioms pass_n5_old8

def codes_n5_old9 : List Nat := [1561,2041,2065,2281,2809,3362,3386,3602,2833,3364,3388,3604,3541,3725,3749,3845]
theorem pass_n5_old9 : rowOK 4 31 cat5 codes_n5_old9=true := by decide +kernel
#print axioms pass_n5_old9

def codes_n5_old10 : List Nat := [2401,2881,2905,3601,2929,3607,3631,3841,2953,3613,3637,3843,3661,3849,3873,3961]
theorem pass_n5_old10 : rowOK 4 63 cat5 codes_n5_old10=true := by decide +kernel
#print axioms pass_n5_old10
end Formal384b.K7ImportedRows
