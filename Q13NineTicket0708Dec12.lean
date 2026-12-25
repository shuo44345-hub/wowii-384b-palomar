module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0708 : Ticket := .pack [(1,7,8),(0,7,8),(1,6,7),(2,3,6)]
theorem a0708 : certify 1574119 t0708 = true := by decide +kernel
#print axioms a0708
def t0709 : Ticket := .alt (.pack [(1,7,8),(0,6,8),(2,3,6),(0,6,7),(2,7,8),(1,6,8),(1,6,7),(0,7,8),(0,1,6),(2,3,7),(2,3,8),(1,2,8),(1,2,7),(2,3,5),(2,3,4)]) (.cut 1 (.cut 0 (.alt (.tie 0 1 2) (.alt (.tie 0 1 4) (.cut 6 (.alt (.alt (.tie 0 6 2) (.tie 0 6 3)) (.alt (.tie 1 6 2) (.alt (.tie 1 6 3) (.cut 5 (.alt (.tie 0 5 2) (.tie 1 5 2)) (.pack [(1,4,8),(0,4,8)]))))) (.pack [(1,7,8),(0,7,8)])))) (.alt (.pack [(1,6,7),(1,6,8),(1,7,8)]) (.cut 3 (.alt (.tie 1 3 2) (.cut 8 (.tie 3 8 3) (.pack [(2,3,7),(1,6,7)]))) (.pack [(2,7,8),(1,6,7)])))) (.alt (.pack [(0,6,7),(0,6,8),(0,7,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.cut 3 (.alt (.tie 3 6 2) (.cut 5 (.tie 3 5 2) (.pack [(0,4,8)]))) (.pack [(0,6,7)]))) (.pack [(0,7,8)])) (.pack [(0,6,8),(2,3,8)]))))
theorem a0709 : certify 1589447 t0709 = true := by decide +kernel
#print axioms a0709
def t0710 : Ticket := .pack [(0,7,8),(1,6,7),(1,6,8),(2,3,6),(1,7,8),(2,3,8)]
theorem a0710 : certify 1589479 t0710 = true := by decide +kernel
#print axioms a0710
def t0711 : Ticket := .pack [(1,6,7),(3,6,7),(6,7,8),(1,5,8)]
theorem a0711 : certify 1590503 t0711 = true := by decide +kernel
#print axioms a0711
def t0712 : Ticket := .alt (.pack [(1,6,7),(0,6,7),(2,3,6),(3,7,8),(1,3,6),(2,3,8),(1,6,8),(0,7,8),(0,1,6),(2,3,7),(1,7,8),(0,6,8),(2,7,8)]) (.cut 1 (.cut 0 (.alt (.tie 0 1 2) (.cut 7 (.alt (.alt (.tie 0 7 2) (.alt (.tie 0 7 3) (.tie 0 7 4))) (.alt (.alt (.tie 1 7 2) (.tie 1 7 3)) (.alt (.tie 1 7 4) (.cut 6 (.tie 6 7 3) (.pack [(1,7,8),(0,7,8)]))))) (.pack [(1,6,8),(0,6,8)]))) (.pack [(1,6,7)])) (.pack [(0,6,7)]))
theorem a0712 : certify 1720519 t0712 = true := by decide +kernel
#print axioms a0712
def t0713 : Ticket := .pack [(1,6,7),(2,3,8),(2,3,7)]
theorem a0713 : certify 1720551 t0713 = true := by decide +kernel
#print axioms a0713
def t0714 : Ticket := .pack [(6,7,8)]
theorem a0714 : certify 1721575 t0714 = true := by decide +kernel
#print axioms a0714
def t0715 : Ticket := .alt (.pack [(2,6,8),(1,4,8),(2,3,4),(2,6,7),(0,1,6),(0,3,8),(1,4,7),(0,3,7),(6,7,8),(2,7,8),(4,7,8),(3,7,8),(0,1,7),(1,6,7),(0,6,7),(3,4,7),(2,4,7),(2,3,7),(2,5,6),(1,7,8),(1,4,5),(0,7,8),(0,3,5)]) (.cut 7 (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 6 7 2)) (.alt (.tie 6 7 3) (.cut 2 (.alt (.tie 2 6 2) (.alt (.tie 2 6 3) (.tie 2 7 3))) (.alt (.pack [(3,4,7),(3,4,8)]) (.cut 4 (.alt (.tie 4 6 2) (.cut 3 (.tie 3 4 2) (.pack [(2,4,8),(2,4,7)]))) (.pack [(2,3,8),(2,3,7)])))))) (.alt (.pack [(0,1,8),(0,1,7)]) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 7 2)) (.alt (.tie 4 7 3) (.cut 3 (.alt (.tie 3 4 2) (.tie 3 7 3)) (.pack [(2,4,7),(2,4,8)])))) (.alt (.pack [(2,3,7),(2,3,8),(0,1,7)]) (.cut 8 (.tie 7 8 2) (.pack [(0,3,7)])))))) (.alt (.pack [(2,6,8),(1,4,8),(0,3,8)]) (.cut 6 (.cut 2 (.alt (.tie 2 6 2) (.tie 2 6 3)) (.alt (.pack [(3,4,8),(3,4,7)]) (.cut 4 (.alt (.tie 4 6 2) (.cut 3 (.tie 3 4 2) (.pack [(2,4,8),(2,4,7)]))) (.pack [(2,3,8),(2,3,7)])))) (.alt (.pack [(0,1,8),(0,1,7)]) (.cut 4 (.cut 3 (.tie 3 4 2) (.pack [(2,4,8),(2,4,7)])) (.pack [(2,3,8),(2,3,7)]))))))
theorem a0715 : certify 655562 t0715 = true := by decide +kernel
#print axioms a0715
end Formal384b.Q13NineWord
