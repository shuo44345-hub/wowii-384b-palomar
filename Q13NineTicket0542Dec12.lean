module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0542 : Ticket := .alt (.pack [(0,6,7),(1,2,6),(0,6,8),(2,6,7),(1,6,7),(0,5,6),(0,4,6),(0,3,8),(0,3,7),(2,7,8)]) (.cut 0 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 0 7 2)) (.alt (.pack [(0,6,8)]) (.cut 8 (.tie 0 8 2) (.pack [(0,6,7)])))) (.pack [(6,7,8)]))
theorem a0542 : certify 1703939 t0542 = true := by decide +kernel
#print axioms a0542
def t0543 : Ticket := .pack [(6,7,8)]
theorem a0543 : certify 1703971 t0543 = true := by decide +kernel
#print axioms a0543
def t0544 : Ticket := .pack [(1,7,8)]
theorem a0544 : certify 1704963 t0544 = true := by decide +kernel
#print axioms a0544
def t0545 : Ticket := .pack [(6,7,8)]
theorem a0545 : certify 1704995 t0545 = true := by decide +kernel
#print axioms a0545
def t0546 : Ticket := .pack [(2,7,8),(6,7,8)]
theorem a0546 : certify 1721347 t0546 = true := by decide +kernel
#print axioms a0546
def t0547 : Ticket := .pack [(6,7,8)]
theorem a0547 : certify 1721379 t0547 = true := by decide +kernel
#print axioms a0547
def t0548 : Ticket := .pack [(0,6,7),(3,7,8),(3,6,7),(0,3,7),(3,6,8),(2,6,8),(1,6,8)]
theorem a0548 : certify 148487 t0548 = true := by decide +kernel
#print axioms a0548
def t0549 : Ticket := .pack [(6,7,8),(3,6,8),(2,6,8),(1,6,8)]
theorem a0549 : certify 148519 t0549 = true := by decide +kernel
#print axioms a0549
end Formal384b.Q13NineWord
