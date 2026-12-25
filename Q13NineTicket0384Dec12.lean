module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0384 : Ticket := .pack [(3,4,6),(4,6,8)]
theorem a0384 : certify 1310520 t0384 = true := by decide +kernel
#print axioms a0384
def t0385 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0385 : certify 1507000 t0385 = true := by decide +kernel
#print axioms a0385
def t0386 : Ticket := .pack [(0,4,6),(5,6,7)]
theorem a0386 : certify 1507248 t0386 = true := by decide +kernel
#print axioms a0386
def t0387 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0387 : certify 1539512 t0387 = true := by decide +kernel
#print axioms a0387
def t0388 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0388 : certify 1540008 t0388 = true := by decide +kernel
#print axioms a0388
def t0389 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0389 : certify 1570040 t0389 = true := by decide +kernel
#print axioms a0389
def t0390 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0390 : certify 1570164 t0390 = true := by decide +kernel
#print axioms a0390
def t0391 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0391 : certify 1570660 t0391 = true := by decide +kernel
#print axioms a0391
end Formal384b.Q13NineWord
