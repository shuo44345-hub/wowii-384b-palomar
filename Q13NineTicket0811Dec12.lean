module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0811 : Ticket := .pack [(1,5,6),(4,6,7)]
theorem a0811 : certify 1720815 t0811 = true := by decide +kernel
#print axioms a0811
def t0812 : Ticket := .pack [(6,7,8)]
theorem a0812 : certify 1721839 t0812 = true := by decide +kernel
#print axioms a0812
def t0813 : Ticket := .pack [(3,6,7),(1,2,7)]
theorem a0813 : certify 150759 t0813 = true := by decide +kernel
#print axioms a0813
def t0814 : Ticket := .alt (.pack [(3,7,8),(2,7,8),(1,7,8),(0,7,8),(2,3,7),(1,3,8),(2,3,6),(2,3,4),(1,3,7),(2,3,8),(1,3,6),(1,3,4)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 4 6 2) (.tie 4 6 3))) (.alt (.pack [(2,3,6),(0,1,6)]) (.cut 3 (.alt (.tie 3 6 3) (.cut 2 (.alt (.alt (.tie 2 3 3) (.alt (.tie 2 3 4) (.tie 2 3 5))) (.alt (.tie 2 3 6) (.alt (.tie 2 6 3) (.cut 1 (.alt (.alt (.alt (.tie 1 2 3) (.tie 1 2 4)) (.alt (.tie 1 2 5) (.alt (.tie 1 2 6) (.tie 1 3 3)))) (.alt (.alt (.tie 1 3 4) (.tie 1 3 5)) (.alt (.tie 1 3 6) (.alt (.tie 1 6 3) (.cut 0 (.alt (.tie 0 1 3) (.alt (.tie 0 2 3) (.tie 0 3 3))) (.pack [(3,7,8),(2,7,8),(1,7,8)])))))) (.alt (.pack [(3,7,8),(2,7,8),(0,7,8)]) (.cut 0 (.alt (.tie 0 2 3) (.tie 0 3 3)) (.pack [(3,7,8),(2,7,8)]))))))) (.alt (.pack [(1,7,8),(0,7,8),(3,7,8)]) (.cut 1 (.alt (.tie 1 3 3) (.alt (.tie 1 6 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 3 3)) (.pack [(3,7,8),(1,7,8)])))) (.alt (.pack [(0,7,8),(3,7,8)]) (.cut 0 (.tie 0 3 3) (.pack [(3,7,8)]))))))) (.alt (.pack [(2,7,8),(1,7,8),(0,7,8)]) (.cut 2 (.alt (.tie 2 6 3) (.cut 1 (.alt (.tie 1 2 3) (.alt (.tie 1 6 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 2 3)) (.pack [(2,7,8),(1,7,8)])))) (.alt (.pack [(0,7,8),(2,7,8)]) (.cut 0 (.tie 0 2 3) (.pack [(2,7,8)]))))) (.alt (.pack [(1,7,8),(0,7,8)]) (.cut 1 (.alt (.tie 1 6 3) (.cut 0 (.tie 0 1 3) (.pack [(1,7,8)]))) (.pack [(0,7,8)]))))))))) (.alt (.pack [(2,3,4),(2,3,7),(0,1,4),(2,3,8),(0,1,7),(1,3,8)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 3 (.alt (.tie 3 4 3) (.cut 2 (.alt (.alt (.tie 2 3 3) (.alt (.tie 2 3 4) (.tie 2 3 5))) (.alt (.tie 2 3 6) (.alt (.tie 2 4 3) (.cut 1 (.alt (.alt (.alt (.tie 1 2 3) (.tie 1 2 4)) (.alt (.tie 1 2 5) (.alt (.tie 1 2 6) (.tie 1 3 3)))) (.alt (.alt (.tie 1 3 4) (.tie 1 3 5)) (.alt (.tie 1 3 6) (.alt (.tie 1 4 3) (.cut 0 (.alt (.tie 0 1 3) (.alt (.tie 0 2 3) (.tie 0 3 3))) (.pack [(3,7,8),(2,7,8),(1,7,8)])))))) (.alt (.pack [(3,7,8),(2,7,8),(0,7,8)]) (.cut 0 (.alt (.tie 0 2 3) (.tie 0 3 3)) (.pack [(3,7,8),(2,7,8)]))))))) (.alt (.pack [(1,7,8),(0,7,8),(3,7,8)]) (.cut 1 (.alt (.tie 1 3 3) (.alt (.tie 1 4 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 3 3)) (.pack [(3,7,8),(1,7,8)])))) (.alt (.pack [(0,7,8),(3,7,8)]) (.cut 0 (.tie 0 3 3) (.pack [(3,7,8)]))))))) (.alt (.pack [(2,7,8),(1,7,8),(0,7,8)]) (.cut 2 (.alt (.tie 2 4 3) (.cut 1 (.alt (.tie 1 2 3) (.alt (.tie 1 4 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 2 3)) (.pack [(2,7,8),(1,7,8)])))) (.alt (.pack [(0,7,8),(2,7,8)]) (.cut 0 (.tie 0 2 3) (.pack [(2,7,8)]))))) (.alt (.pack [(1,7,8),(0,7,8)]) (.cut 1 (.alt (.tie 1 4 3) (.cut 0 (.tie 0 1 3) (.pack [(1,7,8)]))) (.pack [(0,7,8)]))))))) (.alt (.pack [(2,3,7),(0,1,7),(1,3,8),(0,2,8),(1,2,7),(0,3,7),(1,3,7),(0,2,7)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 3) (.alt (.tie 2 3 6) (.cut 1 (.alt (.alt (.tie 1 2 3) (.tie 1 2 6)) (.alt (.tie 1 3 3) (.tie 1 3 6))) (.alt (.pack [(3,7,8),(2,7,8)]) (.cut 0 (.alt (.tie 0 2 3) (.tie 0 3 3)) (.pack [(3,7,8),(2,7,8)])))))) (.alt (.pack [(3,7,8),(1,7,8),(0,7,8)]) (.cut 1 (.alt (.tie 1 3 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 3 3)) (.pack [(3,7,8),(1,7,8)]))) (.alt (.pack [(3,7,8),(0,7,8)]) (.cut 0 (.tie 0 3 3) (.pack [(3,7,8)])))))) (.alt (.pack [(2,7,8),(1,7,8),(0,7,8)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 2 3)) (.pack [(2,7,8),(1,7,8)]))) (.alt (.pack [(2,7,8),(0,7,8)]) (.cut 0 (.tie 0 2 3) (.pack [(2,7,8)])))) (.alt (.pack [(1,7,8),(0,7,8)]) (.cut 1 (.cut 0 (.tie 0 1 3) (.pack [(1,7,8)])) (.pack [(0,7,8)])))))))))))
theorem a0814 : certify 526535 t0814 = true := by decide +kernel
#print axioms a0814
end Formal384b.Q13NineWord
