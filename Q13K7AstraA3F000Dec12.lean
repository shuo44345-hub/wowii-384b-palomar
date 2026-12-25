module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n3_old0 : List Nat := [1,8,10,17]
theorem pass_n3_old0 : rowOK 2 0 cat3 codes_n3_old0=true := by decide +kernel
#print axioms pass_n3_old0

def codes_n3_old1 : List Nat := [7,13,15,19]
theorem pass_n3_old1 : rowOK 2 1 cat3 codes_n3_old1=true := by decide +kernel
#print axioms pass_n3_old1
end Formal384b.K7ImportedRows
