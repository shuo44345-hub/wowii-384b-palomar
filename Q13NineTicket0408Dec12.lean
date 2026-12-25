module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0408 : Ticket := .pack [(3,4,6),(6,7,8)]
theorem a0408 : certify 2058744 t0408 = true := by decide +kernel
#print axioms a0408
def t0409 : Ticket := .pack [(3,4,5),(5,7,8)]
theorem a0409 : certify 2059116 t0409 = true := by decide +kernel
#print axioms a0409
def t0410 : Ticket := .pack [(6,7,8)]
theorem a0410 : certify 2060088 t0410 = true := by decide +kernel
#print axioms a0410
def t0411 : Ticket := .pack [(3,4,6),(6,7,8)]
theorem a0411 : certify 2060108 t0411 = true := by decide +kernel
#print axioms a0411
def t0412 : Ticket := .pack [(1,4,6),(4,5,7)]
theorem a0412 : certify 2062769 t0412 = true := by decide +kernel
#print axioms a0412
def t0413 : Ticket := .pack [(1,4,6),(5,6,7)]
theorem a0413 : certify 2063017 t0413 = true := by decide +kernel
#print axioms a0413
def t0414 : Ticket := .pack [(6,7,8)]
theorem a0414 : certify 2063792 t0414 = true := by decide +kernel
#print axioms a0414
def t0415 : Ticket := .pack [(6,7,8)]
theorem a0415 : certify 2064040 t0415 = true := by decide +kernel
#print axioms a0415
end Formal384b.Q13NineWord
