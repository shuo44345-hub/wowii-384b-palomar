module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n6_old8 : List Nat := [6481,8642,13685,15125,13709,15149,28085,28805,27722,32411,38181,38901,38205,38925,45457,46177,35354,36098,41858,42578,41864,42584,46898,47618,48841,49561,50281,51001,50287,51007,51721,52441]
theorem pass_n6_old8 : rowOK 5 23 cat6 codes_n6_old8=true := by decide +kernel
#print axioms pass_n6_old8

def codes_n6_old9 : List Nat := [7201,9361,15845,17299,15869,17323,29525,30337,33890,35291,40341,41781,40365,41805,48337,49057,33914,35297,40343,41783,40367,41807,48338,49058,52657,53377,54601,55321,54607,55327,56041,56761]
theorem pass_n6_old9 : rowOK 5 28 cat6 codes_n6_old9=true := by decide +kernel
#print axioms pass_n6_old9

def codes_n6_old10 : List Nat := [7921,10081,16565,18019,17309,18749,30245,30979,34571,36011,41061,42501,43245,44023,49777,50497,34577,36017,41063,42503,43247,44024,49778,50498,54097,54817,56977,57697,58423,59143,60361,61081]
theorem pass_n6_old10 : rowOK 5 29 cat6 codes_n6_old10=true := by decide +kernel
#print axioms pass_n6_old10

def codes_n6_old11 : List Nat := [8641,10801,18005,19445,18029,19469,30965,31685,36050,36731,43941,44661,43965,44685,51217,51937,36074,36737,43943,44663,43967,44687,51218,51938,55537,56257,59857,60577,59863,60583,61297,62017]
theorem pass_n6_old11 : rowOK 5 31 cat6 codes_n6_old11=true := by decide +kernel
#print axioms pass_n6_old11
end Formal384b.K7ImportedRows
