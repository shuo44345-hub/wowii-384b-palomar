module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0270 : Ticket := .alt (.pack [(3,6,8),(4,5,6),(2,5,8),(3,6,7),(2,5,7),(1,7,8),(0,1,4),(0,7,8),(3,7,8),(2,7,8),(4,6,8),(2,3,8),(2,3,7),(4,5,8),(6,7,8),(1,4,6),(1,4,5),(0,4,6),(0,4,5),(1,3,8),(1,2,8),(0,3,8),(0,2,8),(5,7,8),(1,3,7),(1,2,7),(0,3,7),(0,2,7)]) (.cut 7 (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 7 2)) (.alt (.tie 4 7 3) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.alt (.tie 4 6 2) (.tie 4 6 3))) (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.cut 5 (.alt (.tie 4 5 2) (.tie 5 6 3)) (.pack [(4,6,8),(2,7,8),(6,7,8)]))))) (.alt (.pack [(4,5,8),(3,7,8),(5,7,8)]) (.cut 5 (.tie 5 7 3) (.pack [(4,7,8),(4,6,8)])))))) (.alt (.pack [(5,6,7),(5,6,8),(1,6,8),(1,5,8)]) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 6 7 2)) (.alt (.tie 6 7 3) (.cut 5 (.tie 5 7 3) (.pack [(6,7,8),(4,6,8)])))) (.alt (.pack [(4,5,8),(5,7,8)]) (.cut 5 (.tie 5 7 3) (.pack [(6,7,8),(4,6,8)])))))) (.alt (.pack [(4,5,6)]) (.cut 8 (.cut 4 (.alt (.tie 4 8 2) (.cut 6 (.alt (.tie 4 6 2) (.cut 5 (.tie 4 5 2) (.pack [(4,6,7)]))) (.pack [(4,5,7)]))) (.pack [(5,6,8)])) (.pack [(4,5,6)]))))
theorem a0270 : certify 120368 t0270 = true := by decide +kernel
#print axioms a0270
def t0271 : Ticket := .alt (.pack [(6,7,8),(4,5,6),(3,7,8),(1,7,8),(2,3,5),(0,1,4),(3,5,6),(1,4,6),(2,5,6),(0,4,6),(5,6,8),(4,6,8),(5,6,7),(4,6,7),(2,7,8),(0,7,8),(3,5,8),(2,5,8),(1,4,8),(0,4,8)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 4 5 2) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 4 6 3)) (.alt (.tie 4 6 4) (.alt (.tie 5 6 3) (.tie 5 6 4)))) (.alt (.pack [(4,5,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 4 2) (.tie 3 4 3))) (.alt (.pack [(2,5,8),(2,5,7)]) (.cut 2 (.tie 2 4 3) (.pack [(3,5,7)])))))))) (.alt (.pack [(1,7,8),(1,6,8),(5,6,8),(5,6,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 5 2) (.cut 2 (.alt (.tie 2 3 2) (.tie 2 3 3)) (.pack [(3,5,8)])))) (.alt (.pack [(2,5,8),(2,5,7),(1,2,7),(0,2,7)]) (.cut 2 (.tie 2 5 2) (.pack [(3,5,8)]))))))) (.alt (.pack [(3,7,8),(3,6,8),(4,6,7),(4,6,8)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 4 2) (.cut 0 (.alt (.tie 0 1 2) (.tie 0 1 3)) (.pack [(1,4,8)])))) (.alt (.pack [(0,4,8),(0,4,7),(0,3,7),(0,2,7)]) (.cut 0 (.tie 0 4 2) (.pack [(2,3,5)]))))) (.alt (.pack [(1,6,8),(5,6,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 2 3 2) (.tie 2 3 3))) (.alt (.pack [(3,5,8)]) (.cut 1 (.tie 1 3 2) (.pack [(0,4,8)]))))) (.alt (.pack [(2,5,8)]) (.cut 7 (.cut 6 (.tie 6 7 3) (.pack [(2,5,7)])) (.pack [(2,5,6)]))))))))
theorem a0271 : certify 185904 t0271 = true := by decide +kernel
#print axioms a0271
end Formal384b.Q13NineWord
