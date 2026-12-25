module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0400 : Ticket := .pack [(6,7,8)]
theorem a0400 : certify 1832760 t0400 = true := by decide +kernel
#print axioms a0400
def t0401 : Ticket := .pack [(6,7,8)]
theorem a0401 : certify 1834289 t0401 = true := by decide +kernel
#print axioms a0401
def t0402 : Ticket := .pack [(6,7,8)]
theorem a0402 : certify 1834800 t0402 = true := by decide +kernel
#print axioms a0402
def t0403 : Ticket := .pack [(4,5,6)]
theorem a0403 : certify 1957560 t0403 = true := by decide +kernel
#print axioms a0403
def t0404 : Ticket := .pack [(4,5,6)]
theorem a0404 : certify 1965488 t0404 = true := by decide +kernel
#print axioms a0404
def t0405 : Ticket := .pack [(3,5,6)]
theorem a0405 : certify 1965860 t0405 = true := by decide +kernel
#print axioms a0405
def t0406 : Ticket := .pack [(6,7,8)]
theorem a0406 : certify 2027320 t0406 = true := by decide +kernel
#print axioms a0406
def t0407 : Ticket := .pack [(6,7,8)]
theorem a0407 : certify 2055864 t0407 = true := by decide +kernel
#print axioms a0407
end Formal384b.Q13NineWord
