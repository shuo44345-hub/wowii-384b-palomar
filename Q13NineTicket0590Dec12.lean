module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0590 : Ticket := .pack [(6,7,8)]
theorem a0590 : certify 1590372 t0590 = true := by decide +kernel
#print axioms a0590
def t0591 : Ticket := .pack [(6,7,8)]
theorem a0591 : certify 1721444 t0591 = true := by decide +kernel
#print axioms a0591
def t0592 : Ticket := .alt (.pack [(2,3,8),(1,6,8),(2,3,7),(1,6,7),(6,7,8),(0,6,8),(0,6,7),(1,3,7),(0,2,7)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.cut 8 (.alt (.tie 7 8 2) (.cut 6 (.tie 6 7 2) (.cut 3 (.tie 3 7 2) (.pack [(1,7,8)])))) (.alt (.pack [(2,3,7)]) (.cut 6 (.tie 6 7 2) (.cut 3 (.tie 3 7 2) (.pack [(1,7,8)])))))) (.alt (.pack [(2,3,8)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.cut 6 (.cut 3 (.tie 3 6 2) (.cut 0 (.tie 0 6 2) (.pack [(2,7,8)]))) (.cut 3 (.cut 2 (.tie 2 3 2) (.pack [(1,3,7)])) (.pack [(1,7,8)])))) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 3 (.tie 3 6 2) (.cut 0 (.tie 0 6 2) (.pack [(2,7,8)])))) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.tie 2 3 2) (.pack [(1,3,7)]))) (.alt (.pack [(1,7,8)]) (.cut 2 (.cap 0 [(2,1,0)]) (.cut 1 (.cap 0 [(1,1,0)]) (.cut 0 (.cap 0 [(0,1,0)]) (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,2)]))))))))))))
theorem a0592 : certify 147525 t0592 = true := by decide +kernel
#print axioms a0592
def t0593 : Ticket := .pack [(6,7,8),(0,7,8),(1,6,7),(0,6,7),(2,6,8),(2,3,8)]
theorem a0593 : certify 147557 t0593 = true := by decide +kernel
#print axioms a0593
def t0594 : Ticket := .pack [(6,7,8),(1,3,8),(0,2,8),(1,3,7),(1,7,8)]
theorem a0594 : certify 148581 t0594 = true := by decide +kernel
#print axioms a0594
def t0595 : Ticket := .pack [(6,7,8)]
theorem a0595 : certify 525413 t0595 = true := by decide +kernel
#print axioms a0595
def t0596 : Ticket := .alt (.pack [(2,7,8),(1,7,8),(2,3,8),(1,4,8),(0,6,8),(1,3,6),(0,2,7),(1,6,7),(0,6,7),(0,4,7),(0,5,6),(0,2,8),(1,6,8),(2,3,7),(1,4,7),(0,4,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.cut 4 (.tie 4 6 2) (.pack [(2,3,8)]))) (.pack [(1,7,8)])) (.pack [(0,6,8)]))
theorem a0596 : certify 540741 t0596 = true := by decide +kernel
#print axioms a0596
def t0597 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(0,6,8),(0,6,7),(1,6,7),(2,3,8),(0,2,7)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.cut 4 (.tie 4 7 2) (.pack [(2,3,8)]))) (.pack [(1,7,8)])) (.pack [(0,6,8)]))
theorem a0597 : certify 540773 t0597 = true := by decide +kernel
#print axioms a0597
end Formal384b.Q13NineWord
