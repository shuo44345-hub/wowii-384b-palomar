module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n7_old31 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,354545,0,284970,284849,889649,0,284250,284129,888929,43741,644223,643501,1333981]
theorem pass_n7_old31 : rowOK 6 247 cat7 codes_n7_old31=true := by decide +kernel
#print axioms pass_n7_old31
end Formal384b.K7ImportedRows
