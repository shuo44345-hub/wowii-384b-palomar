module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n1_old0 : List Nat := [1]
theorem pass_n1_old0 : rowOK 0 0 cat1 codes_n1_old0=true := by decide +kernel
#print axioms pass_n1_old0
end Formal384b.K7ImportedRows
