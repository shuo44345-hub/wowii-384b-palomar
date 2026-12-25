module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n6_old0 : List Nat := [1,817,937,2041,1057,2047,2071,2761,1177,2053,2077,2763,2101,2769,2793,3481,1297,2059,2083,2765,2107,2771,2795,3482,2131,2777,2801,3484,2825,3490,3514,4201]
theorem pass_n6_old0 : rowOK 5 0 cat6 codes_n6_old0=true := by decide +kernel
#print axioms pass_n6_old0

def codes_n6_old1 : List Nat := [721,1459,1579,4339,5083,5863,5983,7081,5107,5869,5989,7083,7801,8521,8545,9241,5131,5875,5995,7085,7802,8522,8546,9242,7804,8524,8548,9244,9961,10681,10705,11401]
theorem pass_n6_old1 : rowOK 5 1 cat6 codes_n6_old1=true := by decide +kernel
#print axioms pass_n6_old1

def codes_n6_old2 : List Nat := [1441,2165,5779,6499,5803,6523,11617,12337,7267,8029,13059,13779,13065,13785,15001,15721,7291,8035,13061,13781,13067,13787,15002,15722,15953,16673,17881,18601,17887,18607,19321,20041]
theorem pass_n6_old2 : rowOK 5 3 cat6 codes_n6_old2=true := by decide +kernel
#print axioms pass_n6_old2

def codes_n6_old3 : List Nat := [2161,2882,7939,8659,7963,8683,14497,15217,7987,8707,14499,15219,14505,15225,20257,20977,9451,10195,17381,18101,17387,18107,21698,22418,17393,18113,21700,22420,21706,22426,23641,24361]
theorem pass_n6_old3 : rowOK 5 7 cat6 codes_n6_old3=true := by decide +kernel
#print axioms pass_n6_old3
end Formal384b.K7ImportedRows
