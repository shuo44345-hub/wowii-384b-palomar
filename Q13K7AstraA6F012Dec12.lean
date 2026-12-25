module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n6_old12 : List Nat := [11521,14402,14522,20162,14690,38186,38306,45365,14810,38210,38330,45371,20450,45653,45659,63241,52577,54023,54143,56903,54311,63961,63985,64681,54431,63963,63987,64683,57191,64741,64743,65401]
theorem pass_n6_old12 : rowOK 5 54 cat6 codes_n6_old12=true := by decide +kernel
#print axioms pass_n6_old12

def codes_n6_old13 : List Nat := [12241,15122,15242,20882,28322,38885,39005,46085,28442,38891,39011,46091,45650,62659,62779,65539,53297,54743,54863,57623,66841,67561,67585,68281,66843,67563,67587,68283,69001,69721,69745,70441]
theorem pass_n6_old13 : rowOK 5 55 cat6 codes_n6_old13=true := by decide +kernel
#print axioms pass_n6_old13

def codes_n6_old14 : List Nat := [12961,17281,17403,21605,34801,41765,41886,46805,40370,43211,48251,49701,54291,63395,66259,67057,40514,48377,43337,49823,54321,66380,63521,67178,70582,71379,71501,72601,73025,74041,74066,74761]
theorem pass_n6_old14 : rowOK 5 58 cat6 codes_n6_old14=true := by decide +kernel
#print axioms pass_n6_old14

def codes_n6_old15 : List Nat := [13681,18001,18123,22325,39605,42485,42606,47525,41810,43931,48971,50421,63379,64099,66979,67699,41954,49097,44057,50543,63500,67100,64220,67820,71302,72022,72144,74902,76201,76921,76946,77641]
theorem pass_n6_old15 : rowOK 5 59 cat6 codes_n6_old15=true := by decide +kernel
#print axioms pass_n6_old15
end Formal384b.K7ImportedRows
