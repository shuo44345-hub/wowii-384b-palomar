module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0694 : Ticket := .alt (.pack [(0,7,8),(2,3,6),(1,6,7),(1,6,8),(3,7,8),(0,1,7),(0,3,8),(2,7,8),(3,6,7),(2,6,7),(3,6,8),(2,6,8),(1,5,6),(1,7,8),(1,4,6),(0,2,7),(0,1,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 6 2) (.tie 3 6 3))) (.alt (.tie 3 7 3) (.alt (.tie 3 7 4) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 3 2) (.cut 2 (.tie 1 2 2) (.pack [(3,6,8)])))) (.alt (.pack [(0,7,8)]) (.cut 2 (.tie 2 3 2) (.pack [(3,6,8)]))))))) (.alt (.pack [(2,6,8)]) (.cut 1 (.alt (.tie 1 6 2) (.alt (.tie 1 7 2) (.cut 5 (.tie 1 5 2) (.pack [(2,4,8)])))) (.pack [(0,7,8)])))))) (.pack [(3,7,8),(2,7,8)])) (.pack [(1,6,8)]))
theorem a0694 : certify 1573094 t0694 = true := by decide +kernel
#print axioms a0694
def t0695 : Ticket := .pack [(1,7,8),(6,7,8),(0,7,8),(1,6,7),(1,6,8)]
theorem a0695 : certify 1574118 t0695 = true := by decide +kernel
#print axioms a0695
def t0696 : Ticket := .alt (.pack [(2,7,8),(0,7,8),(2,3,6),(3,6,7),(3,7,8),(2,3,7),(3,6,8),(2,3,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.alt (.tie 6 7 4) (.tie 6 7 5))) (.pack [(3,7,8)])) (.pack [(3,6,8)]))
theorem a0696 : certify 1589478 t0696 = true := by decide +kernel
#print axioms a0696
def t0697 : Ticket := .pack [(6,7,8),(1,7,8),(0,1,6),(1,6,7)]
theorem a0697 : certify 1590502 t0697 = true := by decide +kernel
#print axioms a0697
def t0698 : Ticket := .pack [(6,7,8)]
theorem a0698 : certify 1721574 t0698 = true := by decide +kernel
#print axioms a0698
def t0699 : Ticket := .pack [(2,3,7),(1,6,7),(2,3,8)]
theorem a0699 : certify 148711 t0699 = true := by decide +kernel
#print axioms a0699
def t0700 : Ticket := .alt (.pack [(1,7,8),(2,3,8),(2,3,4),(0,4,8),(2,3,7),(0,6,7),(0,7,8),(1,6,8),(1,6,7),(1,2,8),(2,7,8),(0,6,8),(1,4,8),(1,2,7)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 1 (.alt (.tie 1 4 2) (.cut 0 (.tie 0 1 2) (.pack [(1,7,8)]))) (.pack [(0,7,8),(0,6,7),(0,6,8)]))) (.alt (.pack [(2,3,7),(2,3,8)]) (.cut 8 (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 8 3) (.cut 7 (.tie 3 7 3) (.pack [(2,3,8)])))) (.alt (.pack [(2,7,8)]) (.cut 1 (.alt (.tie 1 8 2) (.cut 7 (.tie 7 8 4) (.pack [(2,3,8)]))) (.pack [(0,7,8)])))) (.pack [(2,3,7),(1,6,7)]))))
theorem a0700 : certify 540871 t0700 = true := by decide +kernel
#print axioms a0700
def t0701 : Ticket := .alt (.pack [(0,7,8),(1,6,8),(1,6,7),(1,7,8),(0,2,7),(2,3,8),(2,3,7),(2,3,4)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(1,6,8)])) (.pack [(1,6,7)]))
theorem a0701 : certify 540903 t0701 = true := by decide +kernel
#print axioms a0701
end Formal384b.Q13NineWord
