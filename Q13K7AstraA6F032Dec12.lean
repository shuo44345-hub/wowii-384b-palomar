module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n6_old32 : List Nat := [65521,69841,69961,81361,70081,81385,81505,84241,88201,99409,99529,106562,99649,106586,106706,108722,88321,99433,99553,106564,99673,106588,106708,108724,100513,108061,108181,110165,108301,110189,110309,110885]
theorem pass_n6_old32 : rowOK 5 511 cat6 codes_n6_old32=true := by decide +kernel
#print axioms pass_n6_old32

def codes_n6_old33 : List Nat := [84961,88561,88681,100801,88801,100825,100945,108721,88921,100849,100969,108727,101089,108751,108871,110881,89041,100873,100993,108733,101113,108757,108877,110883,101233,108781,108901,110889,109021,110913,111033,111601]
theorem pass_n6_old33 : rowOK 5 1023 cat6 codes_n6_old33=true := by decide +kernel
#print axioms pass_n6_old33
end Formal384b.K7ImportedRows
