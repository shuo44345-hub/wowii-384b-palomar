module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0293 : Ticket := .alt (.pack [(6,7,8),(4,7,8),(1,5,6),(3,7,8),(2,5,6),(2,4,6),(0,1,3),(0,2,4),(1,3,5),(5,7,8),(3,4,8),(3,4,7),(0,3,4),(2,4,5),(1,3,6),(2,7,8),(1,7,8),(0,7,8),(5,6,7)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.tie 1 2 2)) (.alt (.tie 1 2 3) (.alt (.tie 1 2 4) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 1 2) (.tie 0 1 3))) (.alt (.tie 0 2 2) (.alt (.tie 0 2 3) (.cut 4 (.alt (.alt (.tie 1 4 2) (.tie 1 4 3)) (.alt (.tie 2 4 2) (.alt (.tie 2 4 3) (.cut 3 (.alt (.tie 1 3 2) (.tie 2 3 3)) (.pack [(4,7,8)]))))) (.alt (.pack [(0,1,3),(0,2,8)]) (.cut 3 (.tie 1 3 2) (.pack [(4,7,8)]))))))) (.alt (.pack [(2,4,8),(3,4,8),(2,4,7),(1,3,8),(1,3,7),(3,4,7),(4,7,8),(3,7,8),(2,4,6),(2,4,5),(1,3,6),(1,3,5)]) (.cut 6 (.alt (.alt (.tie 1 6 2) (.alt (.tie 1 6 3) (.tie 1 6 4))) (.alt (.alt (.tie 2 6 2) (.tie 2 6 3)) (.alt (.tie 2 6 4) (.cut 5 (.alt (.alt (.tie 1 5 2) (.tie 2 5 2)) (.alt (.tie 5 6 4) (.tie 5 6 5))) (.pack [(2,4,6),(2,6,8)]))))) (.pack [(2,4,5),(1,3,5)]))))))) (.alt (.pack [(2,5,6),(3,6,8),(3,5,8),(3,7,8),(0,7,8)]) (.cut 4 (.alt (.tie 2 4 2) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 2 2)) (.alt (.tie 0 2 3) (.alt (.tie 0 4 2) (.tie 0 4 3)))) (.alt (.pack [(1,3,8)]) (.cut 6 (.tie 2 6 2) (.pack [(2,4,5)]))))) (.pack [(0,1,3),(0,3,8),(0,3,7)]))))) (.alt (.pack [(1,5,6),(4,6,8),(4,5,8),(4,7,8),(0,7,8),(5,6,7)]) (.cut 3 (.cut 1 (.alt (.tie 1 3 2) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 1 2)) (.alt (.tie 0 1 3) (.alt (.tie 0 3 2) (.tie 0 3 3)))) (.alt (.pack [(2,4,8)]) (.cut 6 (.tie 1 6 2) (.pack [(2,4,5)]))))) (.pack [(0,3,4),(5,6,7)])) (.pack [(0,2,4),(0,4,8),(0,4,7)]))))
theorem a0293 : certify 985456 t0293 = true := by decide +kernel
#print axioms a0293
end Formal384b.Q13NineWord
