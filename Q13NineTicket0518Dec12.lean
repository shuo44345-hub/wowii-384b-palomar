module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0518 : Ticket := .pack [(6,7,8)]
theorem a0518 : certify 16385 t0518 = true := by decide +kernel
#print axioms a0518
def t0519 : Ticket := .pack [(6,7,8)]
theorem a0519 : certify 16417 t0519 = true := by decide +kernel
#print axioms a0519
def t0520 : Ticket := .pack [(6,7,8)]
theorem a0520 : certify 17441 t0520 = true := by decide +kernel
#print axioms a0520
def t0521 : Ticket := .pack [(6,7,8)]
theorem a0521 : certify 147457 t0521 = true := by decide +kernel
#print axioms a0521
def t0522 : Ticket := .pack [(6,7,8)]
theorem a0522 : certify 147489 t0522 = true := by decide +kernel
#print axioms a0522
def t0523 : Ticket := .pack [(6,7,8)]
theorem a0523 : certify 148513 t0523 = true := by decide +kernel
#print axioms a0523
def t0524 : Ticket := .pack [(6,7,8)]
theorem a0524 : certify 671745 t0524 = true := by decide +kernel
#print axioms a0524
def t0525 : Ticket := .pack [(6,7,8)]
theorem a0525 : certify 671777 t0525 = true := by decide +kernel
#print axioms a0525
end Formal384b.Q13NineWord
