module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n5_old0 : List Nat := [1,139,163,337,187,339,345,457,211,341,347,458,353,460,466,577]
theorem pass_n5_old0 : rowOK 4 0 cat5 codes_n5_old0=true := by decide +kernel
#print axioms pass_n5_old0

def codes_n5_old1 : List Nat := [121,245,269,605,731,861,885,1057,737,863,887,1058,1177,1297,1303,1417]
theorem pass_n5_old1 : rowOK 4 1 cat5 codes_n5_old1=true := by decide +kernel
#print axioms pass_n5_old1

def codes_n5_old2 : List Nat := [241,362,845,965,851,971,1459,1579,1097,1223,1700,1820,1702,1822,2017,2137]
theorem pass_n5_old2 : rowOK 4 3 cat5 codes_n5_old2=true := by decide +kernel
#print axioms pass_n5_old2

def codes_n5_old3 : List Nat := [361,481,1205,1325,1211,1331,1939,2059,1217,1337,1940,2060,1942,2062,2179,2299]
theorem pass_n5_old3 : rowOK 4 7 cat5 codes_n5_old3=true := by decide +kernel
#print axioms pass_n5_old3
end Formal384b.K7ImportedRows
