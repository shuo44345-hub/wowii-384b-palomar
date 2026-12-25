module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0440 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0440 : certify 1503100 t0440 = true := by decide +kernel
#print axioms a0440
def t0441 : Ticket := .pack [(6,7,8)]
theorem a0441 : certify 1736636 t0441 = true := by decide +kernel
#print axioms a0441
def t0442 : Ticket := .pack [(6,7,8)]
theorem a0442 : certify 1765244 t0442 = true := by decide +kernel
#print axioms a0442
def t0443 : Ticket := .pack [(6,7,8)]
theorem a0443 : certify 1802168 t0443 = true := by decide +kernel
#print axioms a0443
def t0444 : Ticket := .pack [(6,7,8)]
theorem a0444 : certify 1832820 t0444 = true := by decide +kernel
#print axioms a0444
def t0445 : Ticket := .pack [(6,7,8)]
theorem a0445 : certify 1834808 t0445 = true := by decide +kernel
#print axioms a0445
def t0446 : Ticket := .pack [(3,5,6)]
theorem a0446 : certify 1900468 t0446 = true := by decide +kernel
#print axioms a0446
def t0447 : Ticket := .pack [(4,5,6)]
theorem a0447 : certify 1957624 t0447 = true := by decide +kernel
#print axioms a0447
end Formal384b.Q13NineWord
