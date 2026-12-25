module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0859 : Ticket := .alt (.pack [(1,7,8),(1,6,7),(3,6,8),(1,4,8),(2,6,8),(3,6,7),(1,6,8),(2,6,7),(1,4,7),(6,7,8),(0,3,8),(0,3,7),(0,2,8),(0,2,7)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 4 2) (.tie 2 5 3))) (.pack [(0,7,8),(1,6,8),(1,6,7)]))))) (.alt (.pack [(1,6,7),(1,6,8),(2,6,8),(2,6,7)]) (.cut 2 (.alt (.tie 2 4 2) (.tie 2 5 3)) (.pack [(0,7,8)])))))) (.alt (.pack [(1,7,8),(1,6,8),(1,6,7)]) (.cut 3 (.cut 2 (.tie 2 3 2) (.pack [(1,6,8),(1,6,7)])) (.pack [(1,6,8),(1,6,7)]))))) (.alt (.pack [(1,4,7),(1,4,8),(0,3,8),(0,3,7),(3,4,8),(3,4,7)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 3) (.cut 8 (.alt (.tie 2 8 3) (.tie 3 8 3)) (.pack [(1,6,7)]))) (.alt (.pack [(3,4,6)]) (.cut 7 (.tie 3 7 2) (.pack [(3,6,8)])))) (.alt (.pack [(2,4,6)]) (.cut 8 (.cut 4 (.tie 4 8 3) (.pack [(1,5,7)])) (.pack [(3,6,7)]))))))
theorem a0859 : certify 1576169 t0859 = true := by decide +kernel
#print axioms a0859
def t0860 : Ticket := .alt (.pack [(2,7,8),(1,6,8),(0,3,6),(1,6,7),(1,4,8),(1,7,8),(0,2,7),(0,2,8),(2,6,8),(2,4,8),(1,3,6),(3,4,8),(2,4,7),(1,4,7),(3,6,8),(3,6,7),(4,7,8),(3,4,7),(0,7,8),(1,4,5),(0,6,7)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 5 2)) (.alt (.tie 0 5 3) (.cut 4 (.alt (.tie 0 4 2) (.alt (.tie 4 5 2) (.cut 3 (.alt (.tie 3 4 2) (.tie 3 5 3)) (.pack [(6,7,8)])))) (.pack [(2,7,8),(1,7,8)])))) (.alt (.pack [(3,6,8),(3,6,7),(2,6,8)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 4 5 2) (.cut 3 (.alt (.tie 3 4 2) (.tie 3 5 3)) (.pack [(1,6,7),(1,6,8)])))) (.alt (.pack [(2,7,8)]) (.cut 7 (.tie 5 7 2) (.pack [(1,6,8)]))))))) (.alt (.pack [(0,3,6),(1,4,8),(3,4,8),(0,2,7),(2,4,8),(2,4,7),(0,2,8)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 6 2) (.cut 3 (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.tie 3 6 3))) (.pack [(1,4,6),(4,7,8)])))) (.alt (.pack [(2,7,8),(2,4,7),(6,7,8)]) (.cut 4 (.tie 4 6 2) (.pack [(2,7,8)]))))) (.alt (.pack [(1,7,8),(1,4,7),(3,4,7)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 3) (.cut 8 (.tie 2 8 5) (.pack [(3,4,7)]))) (.alt (.pack [(3,4,8),(3,4,7),(0,3,5)]) (.cut 8 (.tie 3 8 3) (.pack [(3,4,7),(0,3,7)])))) (.pack [(1,6,7),(0,6,7),(0,6,8)]))))))
theorem a0860 : certify 1591497 t0860 = true := by decide +kernel
#print axioms a0860
def t0861 : Ticket := .alt (.pack [(1,6,7),(1,6,8),(0,3,6),(3,6,7),(3,6,8),(1,4,8),(0,2,8),(0,3,8),(0,7,8),(2,7,8),(6,7,8),(0,3,7),(2,4,7),(1,4,7),(3,4,8),(3,4,7),(1,7,8),(0,2,7)]) (.cut 3 (.cut 4 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 3 5 2) (.tie 3 5 3))) (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 7 (.tie 4 7 4) (.pack [(1,6,8)]))))) (.alt (.pack [(0,3,8),(2,4,8),(1,4,8)]) (.cut 7 (.alt (.alt (.cap 0 [(7,1,0)]) (.tie 3 7 2)) (.alt (.tie 3 7 3) (.alt (.tie 4 7 2) (.cut 8 (.tie 3 8 3) (.pack [(0,3,6)]))))) (.alt (.pack [(0,3,6)]) (.cut 8 (.tie 3 8 3) (.pack [(0,3,6)])))))))) (.alt (.pack [(1,6,7),(2,6,8),(1,3,6),(1,2,6),(1,7,8),(0,3,5)]) (.cut 1 (.alt (.tie 1 3 2) (.tie 1 3 3)) (.pack [(3,6,7)])))) (.pack [(0,7,8),(1,6,8),(1,4,6),(6,7,8),(1,6,7),(0,6,7)]))
theorem a0861 : certify 1591529 t0861 = true := by decide +kernel
#print axioms a0861
def t0862 : Ticket := .alt (.pack [(1,7,8),(0,3,6),(1,6,8),(1,6,7),(6,7,8),(3,6,8),(3,6,7)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 5 3) (.cut 2 (.tie 2 3 2) (.pack [(1,7,8)])))) (.pack [(6,7,8),(1,6,8),(1,6,7)]))) (.alt (.pack [(1,7,8),(2,7,8)]) (.cut 3 (.cut 2 (.tie 2 3 2) (.pack [(1,7,8)])) (.pack [(1,6,8),(1,6,7)])))) (.pack [(0,3,6)]))
theorem a0862 : certify 1592521 t0862 = true := by decide +kernel
#print axioms a0862
def t0863 : Ticket := .alt (.pack [(1,6,7),(6,7,8),(3,6,7),(3,6,8),(0,2,8),(1,4,7)]) (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(3,6,7)])) (.pack [(2,4,7)]))
theorem a0863 : certify 1592553 t0863 = true := by decide +kernel
#print axioms a0863
end Formal384b.Q13NineWord
