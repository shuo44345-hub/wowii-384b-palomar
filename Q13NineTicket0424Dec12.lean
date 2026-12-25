module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0424 : Ticket := .pack [(1,3,6)]
theorem a0424 : certify 2093924 t0424 = true := by decide +kernel
#print axioms a0424
def t0425 : Ticket := .pack [(1,2,3)]
theorem a0425 : certify 2094854 t0425 = true := by decide +kernel
#print axioms a0425
def t0426 : Ticket := .pack [(6,7,8)]
theorem a0426 : certify 2094884 t0426 = true := by decide +kernel
#print axioms a0426
def t0427 : Ticket := .pack [(6,7,8)]
theorem a0427 : certify 2094896 t0427 = true := by decide +kernel
#print axioms a0427
def t0428 : Ticket := .pack [(1,5,6)]
theorem a0428 : certify 2095536 t0428 = true := by decide +kernel
#print axioms a0428
def t0429 : Ticket := .pack [(1,5,6)]
theorem a0429 : certify 2095905 t0429 = true := by decide +kernel
#print axioms a0429
def t0430 : Ticket := .pack [(6,7,8)]
theorem a0430 : certify 2096432 t0430 = true := by decide +kernel
#print axioms a0430
def t0431 : Ticket := .pack [(6,7,8)]
theorem a0431 : certify 2096673 t0431 = true := by decide +kernel
#print axioms a0431
end Formal384b.Q13NineWord
