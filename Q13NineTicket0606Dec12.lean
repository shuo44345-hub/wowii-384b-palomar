module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0606 : Ticket := .alt (.pack [(2,7,8),(1,3,6),(0,6,7),(1,6,7),(1,6,8),(1,7,8),(2,3,8),(0,2,7),(0,6,8),(2,3,6),(0,5,6),(0,4,6),(0,2,6),(0,2,8)]) (.cut 0 (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 0 1 2) (.cut 6 (.alt (.tie 0 6 2) (.tie 1 6 3)) (.pack [(1,7,8)])))) (.alt (.pack [(3,6,8),(0,6,7)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 0 7 2)) (.alt (.pack [(0,6,8)]) (.cut 8 (.tie 0 8 2) (.pack [(0,6,7)])))))) (.pack [(2,7,8)]))
theorem a0606 : certify 1589317 t0606 = true := by decide +kernel
#print axioms a0606
def t0607 : Ticket := .pack [(0,7,8),(6,7,8),(2,7,8)]
theorem a0607 : certify 1589349 t0607 = true := by decide +kernel
#print axioms a0607
def t0608 : Ticket := .pack [(1,7,8)]
theorem a0608 : certify 1590341 t0608 = true := by decide +kernel
#print axioms a0608
def t0609 : Ticket := .pack [(6,7,8),(0,6,8)]
theorem a0609 : certify 1590373 t0609 = true := by decide +kernel
#print axioms a0609
def t0610 : Ticket := .alt (.pack [(1,6,7),(0,6,7),(0,1,6),(1,3,8),(0,6,8),(0,2,6),(1,6,8),(1,3,7),(1,7,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.tie 6 7 4))) (.pack [(1,7,8)])) (.pack [(1,6,8)]))
theorem a0610 : certify 1720389 t0610 = true := by decide +kernel
#print axioms a0610
def t0611 : Ticket := .pack [(0,7,8),(6,7,8)]
theorem a0611 : certify 1720421 t0611 = true := by decide +kernel
#print axioms a0611
def t0612 : Ticket := .pack [(6,7,8)]
theorem a0612 : certify 1721445 t0612 = true := by decide +kernel
#print axioms a0612
def t0613 : Ticket := .alt (.pack [(0,6,7),(2,7,8),(0,6,8),(1,7,8),(3,7,8)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(2,6,8)])) (.pack [(2,6,7)]))
theorem a0613 : certify 148551 t0613 = true := by decide +kernel
#print axioms a0613
end Formal384b.Q13NineWord
