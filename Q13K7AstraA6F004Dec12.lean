module

public import Q13K7AtlasRowCoverageKernelSpacingDec12
public import Q13K7CountedAtlasData0Dec12

@[expose] public section
namespace Formal384b.K7ImportedRows
open K7AssemblyData K7AtlasCover
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def codes_n6_old4 : List Nat := [2881,3601,10099,10819,10123,10843,18817,19537,10147,10867,18819,19539,18825,19545,23137,23857,10171,10891,18821,19541,18827,19547,23138,23858,18833,19553,23140,23860,23146,23866,24577,25297]
theorem pass_n6_old4 : rowOK 5 15 cat6 codes_n6_old4=true := by decide +kernel
#print axioms pass_n6_old4

def codes_n6_old5 : List Nat := [4321,6485,6605,12245,6725,12269,12389,25925,27002,27961,27985,28681,28009,28687,28711,29401,27122,27962,27986,28682,28010,28688,28712,29402,30121,30841,30865,31561,30889,31567,31591,32281]
theorem pass_n6_old5 : rowOK 5 19 cat6 codes_n6_old5=true := by decide +kernel
#print axioms pass_n6_old5

def codes_n6_old6 : List Nat := [5041,7202,7328,12979,7448,13003,26645,27457,7592,26771,13147,27579,13267,27699,27825,33001,33137,33938,34060,35161,34180,35167,35881,36601,34306,35907,35197,36627,35221,36651,36681,37321]
theorem pass_n6_old6 : rowOK 5 20 cat6 codes_n6_old6=true := by decide +kernel
#print axioms pass_n6_old6

def codes_n6_old7 : List Nat := [5761,7922,8048,13699,12989,14429,27365,28099,13133,27491,14573,28221,37485,38263,38389,39481,33857,34583,34704,39623,40424,41144,42361,43081,40550,42387,41270,43107,43801,44521,44547,45241]
theorem pass_n6_old7 : rowOK 5 21 cat6 codes_n6_old7=true := by decide +kernel
#print axioms pass_n6_old7
end Formal384b.K7ImportedRows
