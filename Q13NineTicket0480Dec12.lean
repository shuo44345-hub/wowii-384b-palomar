module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0480 : Ticket := .pack [(6,7,8)]
theorem a0480 : certify 2064312 t0480 = true := by decide +kernel
#print axioms a0480
def t0481 : Ticket := .pack [(3,4,6)]
theorem a0481 : certify 2072314 t0481 = true := by decide +kernel
#print axioms a0481
def t0482 : Ticket := .pack [(6,7,8)]
theorem a0482 : certify 2088696 t0482 = true := by decide +kernel
#print axioms a0482
def t0483 : Ticket := .pack [(6,7,8)]
theorem a0483 : certify 2088882 t0483 = true := by decide +kernel
#print axioms a0483
def t0484 : Ticket := .pack [(6,7,8)]
theorem a0484 : certify 2094964 t0484 = true := by decide +kernel
#print axioms a0484
def t0485 : Ticket := .pack [(1,5,6)]
theorem a0485 : certify 2095601 t0485 = true := by decide +kernel
#print axioms a0485
def t0486 : Ticket := .pack [(6,7,8)]
theorem a0486 : certify 2096376 t0486 = true := by decide +kernel
#print axioms a0486
def t0487 : Ticket := .pack [(6,7,8)]
theorem a0487 : certify 2096624 t0487 = true := by decide +kernel
#print axioms a0487
end Formal384b.Q13NineWord
