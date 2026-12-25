module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0456 : Ticket := .pack [(4,5,6)]
theorem a0456 : certify 2080240 t0456 = true := by decide +kernel
#print axioms a0456
def t0457 : Ticket := .pack [(2,5,6)]
theorem a0457 : certify 2080674 t0457 = true := by decide +kernel
#print axioms a0457
def t0458 : Ticket := .pack [(6,7,8)]
theorem a0458 : certify 2088632 t0458 = true := by decide +kernel
#print axioms a0458
def t0459 : Ticket := .pack [(6,7,8)]
theorem a0459 : certify 2092856 t0459 = true := by decide +kernel
#print axioms a0459
def t0460 : Ticket := .pack [(6,7,8)]
theorem a0460 : certify 2094328 t0460 = true := by decide +kernel
#print axioms a0460
def t0461 : Ticket := .pack [(6,7,8)]
theorem a0461 : certify 2094452 t0461 = true := by decide +kernel
#print axioms a0461
def t0462 : Ticket := .pack [(1,2,3)]
theorem a0462 : certify 2094855 t0462 = true := by decide +kernel
#print axioms a0462
def t0463 : Ticket := .pack [(6,7,8)]
theorem a0463 : certify 2094904 t0463 = true := by decide +kernel
#print axioms a0463
end Formal384b.Q13NineWord
