module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n4_old0 : List Nat := [1,29,35,67,41,68,70,91]
theorem pass_n4_old0 : rowOK 3 0 cat4 codes_n4_old0=true := by decide +kernel
#print axioms pass_n4_old0

def codes_n4_old1 : List Nat := [25,50,56,98,124,150,156,187]
theorem pass_n4_old1 : rowOK 3 1 cat4 codes_n4_old1=true := by decide +kernel
#print axioms pass_n4_old1

def codes_n4_old2 : List Nat := [49,73,146,170,148,172,197,221]
theorem pass_n4_old2 : rowOK 3 3 cat4 codes_n4_old2=true := by decide +kernel
#print axioms pass_n4_old2

def codes_n4_old3 : List Nat := [97,169,175,217,181,219,225,241]
theorem pass_n4_old3 : rowOK 3 7 cat4 codes_n4_old3=true := by decide +kernel
#print axioms pass_n4_old3
end Formal384b.K7ImportedRows
