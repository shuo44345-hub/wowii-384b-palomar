module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0416 : Ticket := .pack [(2,5,6)]
theorem a0416 : certify 2072184 t0416 = true := by decide +kernel
#print axioms a0416
def t0417 : Ticket := .pack [(4,5,6)]
theorem a0417 : certify 2078068 t0417 = true := by decide +kernel
#print axioms a0417
def t0418 : Ticket := .pack [(4,5,6)]
theorem a0418 : certify 2080176 t0418 = true := by decide +kernel
#print axioms a0418
def t0419 : Ticket := .pack [(6,7,8)]
theorem a0419 : certify 2084472 t0419 = true := by decide +kernel
#print axioms a0419
def t0420 : Ticket := .pack [(6,7,8)]
theorem a0420 : certify 2088497 t0420 = true := by decide +kernel
#print axioms a0420
def t0421 : Ticket := .pack [(6,7,8)]
theorem a0421 : certify 2088752 t0421 = true := by decide +kernel
#print axioms a0421
def t0422 : Ticket := .pack [(6,7,8)]
theorem a0422 : certify 2092848 t0422 = true := by decide +kernel
#print axioms a0422
def t0423 : Ticket := .pack [(1,5,6)]
theorem a0423 : certify 2093552 t0423 = true := by decide +kernel
#print axioms a0423
end Formal384b.Q13NineWord
