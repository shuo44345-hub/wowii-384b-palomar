module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n2_old0 : List Nat := [1,3]
theorem pass_n2_old0 : rowOK 1 0 cat2 codes_n2_old0=true := by decide +kernel
#print axioms pass_n2_old0
end Formal384b.K7ImportedRows
