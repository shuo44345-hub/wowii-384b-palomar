module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0448 : Ticket := .pack [(4,5,6)]
theorem a0448 : certify 1957748 t0448 = true := by decide +kernel
#print axioms a0448
def t0449 : Ticket := .pack [(3,5,6)]
theorem a0449 : certify 1963942 t0449 = true := by decide +kernel
#print axioms a0449
def t0450 : Ticket := .pack [(6,7,8)]
theorem a0450 : certify 2031288 t0450 = true := by decide +kernel
#print axioms a0450
def t0451 : Ticket := .pack [(6,7,8)]
theorem a0451 : certify 2031536 t0451 = true := by decide +kernel
#print axioms a0451
def t0452 : Ticket := .pack [(6,7,8)]
theorem a0452 : certify 2060140 t0452 = true := by decide +kernel
#print axioms a0452
def t0453 : Ticket := .pack [(6,7,8)]
theorem a0453 : certify 2064056 t0453 = true := by decide +kernel
#print axioms a0453
def t0454 : Ticket := .pack [(6,7,8)]
theorem a0454 : certify 2064304 t0454 = true := by decide +kernel
#print axioms a0454
def t0455 : Ticket := .pack [(3,5,6)]
theorem a0455 : certify 2079992 t0455 = true := by decide +kernel
#print axioms a0455
end Formal384b.Q13NineWord
