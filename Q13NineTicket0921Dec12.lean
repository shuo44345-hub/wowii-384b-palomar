module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0921 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(1,6,7),(1,6,8),(0,3,6),(0,6,8),(1,3,6),(4,7,8),(0,2,7),(0,6,7),(0,2,8)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 1 2 2) (.cut 4 (.tie 1 4 2) (.pack [(0,7,8)])))) (.alt (.pack [(0,7,8),(4,7,8)]) (.cut 4 (.alt (.tie 1 4 2) (.cut 5 (.tie 1 5 2) (.pack [(1,6,8)]))) (.alt (.pack [(0,7,8),(0,2,7)]) (.cut 8 (.cut 6 (.tie 6 8 4) (.pack [(1,3,5)])) (.pack [(1,2,5)]))))))) (.alt (.pack [(6,7,8)]) (.cut 4 (.cut 3 (.alt (.tie 3 4 2) (.cut 2 (.tie 2 3 2) (.pack [(0,7,8)]))) (.pack [(0,6,8),(0,6,7)])) (.pack [(0,3,6)]))))
theorem a0921 : certify 1591601 t0921 = true := by decide +kernel
#print axioms a0921
def t0922 : Ticket := .alt (.pack [(6,7,8),(1,7,8),(0,7,8),(1,3,6),(0,3,6)]) (.cut 5 (.cut 3 (.alt (.tie 3 5 3) (.cut 4 (.alt (.tie 3 4 3) (.cut 6 (.tie 3 6 3) (.pack [(1,7,8),(0,7,8)]))) (.pack [(0,3,6),(0,2,8)]))) (.pack [(1,6,7),(4,6,8)])) (.pack [(1,3,6),(1,2,7)]))
theorem a0922 : certify 1592625 t0922 = true := by decide +kernel
#print axioms a0922
def t0923 : Ticket := .alt (.pack [(1,7,8),(6,7,8),(0,7,8),(0,6,8),(0,6,7),(0,4,6),(2,6,8),(0,3,7),(3,7,8),(2,6,7),(0,3,8),(2,7,8),(1,3,7),(5,7,8),(1,2,7),(1,3,8),(1,2,8),(2,4,6),(0,3,4),(1,2,6),(1,6,7),(0,1,7),(0,1,3),(3,4,5),(2,4,5),(1,6,8),(0,1,8),(1,5,7)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 4 2) (.tie 3 4 3))) (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 6 (.alt (.tie 3 6 3) (.tie 4 6 2)) (.pack [(0,7,8)]))))) (.alt (.pack [(0,1,8),(0,7,8),(0,1,7),(1,7,8)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 2 4 2) (.tie 2 5 2))) (.alt (.pack [(0,4,6),(4,5,8),(1,6,8)]) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 4 6 2)) (.alt (.tie 5 6 2) (.tie 5 6 3))) (.alt (.pack [(0,7,8)]) (.cut 0 (.alt (.tie 0 4 2) (.alt (.tie 0 5 2) (.tie 0 5 3))) (.pack [(6,7,8)])))))))))) (.alt (.pack [(1,3,8),(1,2,8),(3,7,8),(1,3,7),(1,2,7)]) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.tie 3 4 2)) (.alt (.tie 3 4 3) (.cut 6 (.alt (.tie 3 6 2) (.alt (.tie 4 6 2) (.cut 0 (.alt (.tie 0 3 2) (.tie 0 6 4)) (.pack [(2,4,6)])))) (.alt (.pack [(0,3,4),(2,7,8)]) (.cut 2 (.tie 2 4 3) (.pack [(1,6,8)])))))) (.alt (.pack [(0,1,8),(0,7,8),(1,7,8),(0,4,6)]) (.cut 2 (.alt (.tie 2 4 2) (.cut 0 (.alt (.tie 0 2 2) (.alt (.tie 0 4 2) (.cut 6 (.tie 2 6 2) (.pack [(0,7,8)])))) (.pack [(2,4,6)]))) (.pack [(0,4,6),(4,5,8)]))))))) (.alt (.pack [(0,6,8),(0,6,7),(2,6,8),(0,3,8),(2,6,7),(0,3,7)]) (.cut 3 (.cut 5 (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 2 (.alt (.alt (.tie 2 3 2) (.tie 2 5 2)) (.alt (.tie 2 5 3) (.cut 1 (.alt (.tie 1 2 2) (.tie 1 3 2)) (.pack [(3,7,8),(2,7,8)])))) (.alt (.pack [(1,6,8),(6,7,8)]) (.cut 7 (.tie 3 7 2) (.pack [(1,6,8)])))))) (.alt (.pack [(1,3,8),(1,2,8),(2,6,7),(1,3,7),(1,2,7)]) (.cut 2 (.tie 2 3 2) (.pack [(6,7,8)])))) (.alt (.pack [(1,2,5),(0,1,8),(0,7,8)]) (.cut 7 (.cut 2 (.tie 2 7 2) (.pack [(1,7,8)])) (.pack [(1,2,5)]))))))
theorem a0923 : certify 1182995 t0923 = true := by decide +kernel
#print axioms a0923
def t0924 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(2,6,7),(2,4,6),(0,1,8),(1,6,8),(2,6,8),(3,7,8),(1,6,7),(0,3,4),(0,1,7)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 3 5 2) (.cut 2 (.tie 2 3 2) (.pack [(1,6,8)])))) (.alt (.pack [(0,7,8),(0,1,8),(0,1,7)]) (.cut 6 (.tie 5 6 2) (.pack [(0,7,8)])))))) (.pack [(2,6,7),(2,6,8)])) (.pack [(2,4,6),(0,3,4)]))
theorem a0924 : certify 1183027 t0924 = true := by decide +kernel
#print axioms a0924
end Formal384b.Q13NineWord
