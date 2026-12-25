module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0464 : Ticket := .pack [(6,7,8)]
theorem a0464 : certify 2094948 t0464 = true := by decide +kernel
#print axioms a0464
def t0465 : Ticket := .pack [(1,5,6)]
theorem a0465 : certify 2095537 t0465 = true := by decide +kernel
#print axioms a0465
def t0466 : Ticket := .pack [(1,5,6)]
theorem a0466 : certify 2095600 t0466 = true := by decide +kernel
#print axioms a0466
def t0467 : Ticket := .pack [(6,7,8)]
theorem a0467 : certify 2096433 t0467 = true := by decide +kernel
#print axioms a0467
def t0468 : Ticket := .pack [(6,7,8)]
theorem a0468 : certify 2096560 t0468 = true := by decide +kernel
#print axioms a0468
def t0469 : Ticket := .pack [(6,7,8)]
theorem a0469 : certify 2096689 t0469 = true := by decide +kernel
#print axioms a0469
def t0470 : Ticket := .pack [(6,7,8)]
theorem a0470 : certify 2096944 t0470 = true := by decide +kernel
#print axioms a0470
def t0471 : Ticket := .pack [(5,6,7)]
theorem a0471 : certify 1015740 t0471 = true := by decide +kernel
#print axioms a0471
end Formal384b.Q13NineWord
