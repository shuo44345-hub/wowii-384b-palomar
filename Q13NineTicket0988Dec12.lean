module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0988 : Ticket := .alt (.pack [(0,1,6),(3,7,8),(2,6,8),(0,1,5),(3,6,8),(2,6,7),(2,4,8),(3,6,7),(2,7,8),(4,7,8),(1,7,8),(0,7,8),(3,4,8),(3,4,7),(2,4,7),(1,3,6),(0,3,6),(1,2,6),(0,2,6),(0,1,8),(0,1,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 5 6 2)) (.alt (.tie 5 6 3) (.cut 4 (.alt (.alt (.tie 4 5 2) (.tie 4 5 3)) (.alt (.tie 4 6 3) (.alt (.tie 4 6 5) (.cut 3 (.alt (.alt (.tie 3 4 2) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.alt (.tie 3 6 4) (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 4 2) (.tie 2 6 4))) (.pack [(3,4,5)]))))) (.alt (.pack [(2,4,5),(2,6,8),(2,6,7)]) (.cut 2 (.alt (.tie 2 4 2) (.alt (.tie 2 5 3) (.tie 2 6 4))) (.pack [(3,4,5)]))))))) (.alt (.pack [(3,7,8),(2,7,8)]) (.cut 3 (.alt (.tie 3 5 2) (.cut 2 (.tie 2 3 2) (.pack [(3,7,8)]))) (.pack [(2,7,8)])))))) (.alt (.pack [(0,1,6),(3,4,8),(2,4,8),(3,4,7),(1,3,6),(0,3,6),(2,4,7)]) (.cut 3 (.alt (.tie 3 6 2) (.alt (.tie 3 6 3) (.cut 2 (.alt (.alt (.tie 2 3 3) (.tie 2 3 4)) (.alt (.tie 2 6 2) (.cut 4 (.alt (.tie 4 6 2) (.cut 7 (.tie 4 7 3) (.pack [(0,1,6)]))) (.pack [(2,3,6)])))) (.pack [(3,4,5),(3,4,6)])))) (.pack [(2,4,5),(2,4,6)]))))) (.alt (.pack [(0,1,5),(3,7,8),(2,7,8),(0,1,8),(0,1,7)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 3) (.tie 2 3 4)) (.pack [(3,4,5)])) (.pack [(2,4,5)]))))
theorem a0988 : certify 1575374 t0988 = true := by decide +kernel
#print axioms a0988
def t0989 : Ticket := .alt (.pack [(0,1,5),(1,3,6),(3,6,8),(3,6,7),(2,6,8),(2,6,7),(1,2,6),(1,6,8),(3,7,8),(0,1,8),(4,7,8),(2,7,8),(0,1,6),(3,4,7)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.tie 1 5 2)) (.alt (.tie 1 5 3) (.cut 4 (.alt (.alt (.tie 1 4 2) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.tie 1 3 2) (.tie 1 3 3)) (.alt (.tie 3 5 2) (.tie 3 5 3))) (.pack [(2,4,5)])))) (.alt (.pack [(3,7,8),(3,6,7),(2,6,8),(3,6,8),(2,6,7)]) (.cut 3 (.alt (.alt (.tie 1 3 2) (.tie 1 3 3)) (.alt (.tie 3 5 2) (.tie 3 5 3))) (.pack [(2,4,5)])))))) (.alt (.pack [(0,7,8),(3,6,7),(2,6,7),(3,6,8),(2,6,8)]) (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.tie 3 5 2) (.cut 8 (.tie 4 8 4) (.pack [(2,6,7)]))) (.pack [(2,4,5)])))) (.pack [(0,3,5),(0,2,5)]))))) (.alt (.pack [(1,3,6),(1,2,6),(0,1,7),(0,3,8),(0,3,7)]) (.cut 7 (.cut 1 (.alt (.tie 1 7 2) (.cut 8 (.alt (.tie 7 8 3) (.cut 6 (.cut 3 (.alt (.tie 3 6 2) (.tie 3 7 5)) (.alt (.pack [(2,6,7)]) (.cut 2 (.tie 2 6 2) (.pack [(3,6,7)])))) (.pack [(0,1,8)]))) (.pack [(1,3,6),(3,6,7)]))) (.pack [(0,7,8),(3,6,8),(2,6,8)])) (.pack [(0,1,5),(0,1,6)]))))
theorem a0989 : certify 1575406 t0989 = true := by decide +kernel
#print axioms a0989
def t0990 : Ticket := .pack [(0,1,5),(3,6,7),(3,6,8),(1,3,6),(0,1,7)]
theorem a0990 : certify 1576430 t0990 = true := by decide +kernel
#print axioms a0990
def t0991 : Ticket := .alt (.pack [(2,7,8),(0,1,6),(3,6,8),(3,6,7),(1,7,8),(0,7,8),(3,7,8),(4,7,8),(3,4,8),(0,1,5)]) (.cut 6 (.cut 5 (.alt (.tie 5 6 2) (.alt (.tie 5 6 3) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 6 5) (.cut 1 (.alt (.alt (.tie 1 4 2) (.alt (.tie 1 4 3) (.tie 1 5 2))) (.alt (.tie 1 5 3) (.alt (.tie 1 6 4) (.cut 0 (.alt (.alt (.tie 0 1 3) (.tie 0 1 4)) (.alt (.tie 0 4 2) (.tie 0 5 2))) (.alt (.pack [(3,6,8),(3,6,7)]) (.cut 7 (.alt (.tie 1 7 3) (.alt (.tie 1 7 4) (.tie 6 7 4))) (.pack [(3,6,8)]))))))) (.alt (.pack [(0,7,8),(0,6,8),(3,6,8),(3,6,7)]) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 5 2) (.tie 3 5 3))) (.pack [(2,4,5),(0,6,8),(0,6,7)])))))) (.alt (.pack [(2,7,8),(3,7,8)]) (.cut 1 (.alt (.alt (.tie 1 5 2) (.tie 1 5 3)) (.alt (.tie 1 6 3) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 5 2) (.tie 0 5 3))) (.pack [(1,2,5),(3,6,8),(3,6,7)])))) (.alt (.pack [(0,7,8),(0,2,5),(3,6,8),(3,6,7)]) (.cut 3 (.tie 3 5 2) (.pack [(2,7,8)])))))))) (.pack [(0,1,6),(2,4,8),(1,2,7),(0,2,7)])) (.pack [(0,1,5)]))
theorem a0991 : certify 1591758 t0991 = true := by decide +kernel
#print axioms a0991
def t0992 : Ticket := .alt (.pack [(0,1,5),(3,4,6),(3,6,8),(3,6,7),(4,7,8),(1,7,8),(1,6,8),(1,6,7)]) (.cut 5 (.cut 3 (.alt (.tie 3 5 3) (.cut 1 (.tie 1 5 3) (.pack [(0,7,8)]))) (.pack [(2,4,5)])) (.pack [(1,3,6)]))
theorem a0992 : certify 1591790 t0992 = true := by decide +kernel
#print axioms a0992
def t0993 : Ticket := .pack [(0,1,5),(3,6,8),(3,6,7)]
theorem a0993 : certify 1592814 t0993 = true := by decide +kernel
#print axioms a0993
end Formal384b.Q13NineWord
