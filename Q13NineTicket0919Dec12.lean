module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0919 : Ticket := .alt (.pack [(6,7,8),(1,7,8),(0,7,8),(1,5,8),(1,6,7),(0,3,6),(1,3,6),(1,2,6),(0,2,6),(0,6,7),(1,6,8),(1,3,5),(1,2,5),(0,3,4),(0,2,4)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 2 3 2) (.tie 2 3 3))) (.alt (.pack [(1,3,5),(0,3,4),(1,3,6),(0,3,6)]) (.cut 5 (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 4 (.alt (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.tie 4 5 2))) (.alt (.tie 4 5 3) (.alt (.tie 4 5 4) (.cut 1 (.alt (.alt (.tie 1 3 2) (.tie 1 3 3)) (.alt (.tie 1 4 2) (.alt (.tie 1 5 2) (.cut 0 (.alt (.tie 0 3 2) (.tie 0 5 2)) (.pack [(6,7,8)]))))) (.alt (.pack [(6,7,8)]) (.cut 0 (.alt (.tie 0 3 2) (.alt (.tie 0 4 2) (.tie 0 5 2))) (.pack [(6,7,8)]))))))) (.pack [(1,3,5),(0,3,6)])))) (.pack [(0,3,4),(1,3,6)]))))) (.alt (.pack [(1,2,5),(0,2,4),(1,5,8),(1,5,7),(1,6,7),(1,2,6),(0,2,6),(1,6,8)]) (.cut 5 (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 5 2)) (.alt (.tie 2 5 3) (.cut 4 (.alt (.alt (.tie 2 4 2) (.alt (.tie 2 4 3) (.tie 4 5 2))) (.alt (.tie 4 5 3) (.alt (.tie 4 5 4) (.cut 1 (.alt (.alt (.tie 1 2 2) (.tie 1 2 3)) (.alt (.tie 1 4 2) (.alt (.tie 1 5 2) (.cut 0 (.alt (.tie 0 2 2) (.tie 0 5 2)) (.pack [(6,7,8)]))))) (.alt (.pack [(6,7,8)]) (.cut 0 (.alt (.tie 0 2 2) (.alt (.tie 0 4 2) (.tie 0 5 2))) (.pack [(6,7,8)]))))))) (.pack [(1,2,5),(0,2,6)])))) (.alt (.pack [(1,5,8),(1,5,7),(0,4,8),(0,4,7)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.alt (.tie 1 5 2) (.cut 0 (.alt (.tie 0 4 2) (.tie 0 5 2)) (.pack [(6,7,8)])))) (.alt (.pack [(6,7,8)]) (.cut 0 (.alt (.tie 0 4 2) (.tie 0 5 2)) (.pack [(6,7,8)])))) (.alt (.pack [(1,3,5),(0,3,6),(0,2,6)]) (.cut 8 (.tie 5 8 4) (.pack [(1,3,5),(1,2,5)])))))) (.alt (.pack [(0,2,4),(1,2,6),(1,3,6)]) (.cut 8 (.cut 7 (.tie 7 8 4) (.pack [(1,3,6),(1,2,6)])) (.pack [(1,3,6),(1,2,6)]))))))
theorem a0919 : certify 1576241 t0919 = true := by decide +kernel
#print axioms a0919
end Formal384b.Q13NineWord
