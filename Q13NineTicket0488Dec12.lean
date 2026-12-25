module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0488 : Ticket := .pack [(6,7,8)]
theorem a0488 : certify 2096824 t0488 = true := by decide +kernel
#print axioms a0488
def t0489 : Ticket := .pack [(6,7,8)]
theorem a0489 : certify 2096952 t0489 = true := by decide +kernel
#print axioms a0489
def t0490 : Ticket := .pack [(6,7,8)]
theorem a0490 : certify 2097072 t0490 = true := by decide +kernel
#print axioms a0490
def t0491 : Ticket := .pack [(5,6,7)]
theorem a0491 : certify 1015804 t0491 = true := by decide +kernel
#print axioms a0491
def t0492 : Ticket := .pack [(6,7,8)]
theorem a0492 : certify 1834876 t0492 = true := by decide +kernel
#print axioms a0492
def t0493 : Ticket := .pack [(6,7,8)]
theorem a0493 : certify 1835000 t0493 = true := by decide +kernel
#print axioms a0493
def t0494 : Ticket := .pack [(6,7,8)]
theorem a0494 : certify 2064316 t0494 = true := by decide +kernel
#print axioms a0494
def t0495 : Ticket := .pack [(6,7,8)]
theorem a0495 : certify 2092924 t0495 = true := by decide +kernel
#print axioms a0495
end Formal384b.Q13NineWord
