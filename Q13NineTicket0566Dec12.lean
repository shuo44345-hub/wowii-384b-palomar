module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0566 : Ticket := .alt (.pack [(2,6,7),(0,1,7)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.cut 7 (.tie 7 8 3) (.pack [(2,6,8)]))) (.alt (.pack [(2,6,7)]) (.cut 7 (.cap 0 [(7,1,0)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 3 (.cap 0 [(3,1,0)]) (.cut 6 (.cut 2 (.tie 2 6 3) (.cut 1 (.tie 1 6 3) (.cut 0 (.tie 0 6 3) (.pack [(6,7,8)])))) (.cut 2 (.cut 1 (.tie 1 2 3) (.cut 0 (.tie 0 2 3) (.pack [(2,7,8)]))) (.cut 1 (.cut 0 (.tie 0 1 3) (.pack [(1,7,8)])) (.pack [(0,7,8)]))))))))))
theorem a0566 : certify 17507 t0566 = true := by decide +kernel
#print axioms a0566
def t0567 : Ticket := .pack [(2,7,8)]
theorem a0567 : certify 131139 t0567 = true := by decide +kernel
#print axioms a0567
def t0568 : Ticket := .pack [(0,7,8)]
theorem a0568 : certify 131171 t0568 = true := by decide +kernel
#print axioms a0568
def t0569 : Ticket := .alt (.pack [(1,7,8),(2,6,7),(1,6,7),(2,6,8)]) (.cut 1 (.cut 0 (.tie 0 1 2) (.pack [(1,7,8)])) (.pack [(0,7,8)]))
theorem a0569 : certify 132195 t0569 = true := by decide +kernel
#print axioms a0569
def t0570 : Ticket := .pack [(2,6,7),(6,7,8),(1,6,7),(0,6,7)]
theorem a0570 : certify 148579 t0570 = true := by decide +kernel
#print axioms a0570
def t0571 : Ticket := .alt (.pack [(2,7,8),(2,4,8),(2,6,7),(1,3,8),(0,6,8),(0,6,7),(1,6,7),(1,2,6),(2,6,8),(1,6,8),(2,4,7),(2,3,7),(6,7,8)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 6 7 2) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.tie 4 6 2)) (.alt (.pack [(2,3,8)]) (.cut 8 (.tie 6 8 2) (.pack [(2,6,7)])))))) (.alt (.pack [(2,6,8)]) (.cut 8 (.tie 6 8 2) (.pack [(2,6,7)]))))) (.alt (.pack [(2,7,8)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 3 (.cap 0 [(3,1,0)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.cut 8 (.cap 0 [(8,1,0)]) (.cut 2 (.tie 2 7 3) (.cut 1 (.tie 1 7 3) (.cut 0 (.tie 0 7 3) (.pack [(6,7,8)])))))) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 2 2) (.tie 1 2 3))) (.alt (.pack [(2,6,7),(2,6,8)]) (.cut 0 (.alt (.tie 0 2 2) (.tie 0 2 3)) (.alt (.pack [(2,5,6),(2,6,7)]) (.cut 8 (.tie 2 8 3) (.pack [(2,6,7)]))))))) (.alt (.pack [(1,6,7),(0,6,7),(1,6,8),(0,6,8)]) (.cut 1 (.cut 0 (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.pack [(1,5,6),(1,6,7)]) (.cut 8 (.tie 1 8 3) (.pack [(1,6,7)])))) (.alt (.pack [(0,5,6),(0,6,7)]) (.cut 8 (.cut 0 (.tie 0 8 3) (.pack [(6,7,8)])) (.pack [(0,6,7)]))))))))))))
theorem a0571 : certify 655427 t0571 = true := by decide +kernel
#print axioms a0571
def t0572 : Ticket := .pack [(0,7,8)]
theorem a0572 : certify 655459 t0572 = true := by decide +kernel
#print axioms a0572
def t0573 : Ticket := .pack [(1,7,8),(0,7,8),(2,6,8)]
theorem a0573 : certify 656483 t0573 = true := by decide +kernel
#print axioms a0573
end Formal384b.Q13NineWord
