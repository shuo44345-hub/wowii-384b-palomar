module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0274 : Ticket := .alt (.pack [(6,7,8),(5,6,8),(4,6,8),(5,6,7),(4,6,7),(3,5,8),(2,4,8),(3,4,8),(3,4,7),(3,5,6),(3,4,6),(2,5,8),(3,5,7),(5,7,8),(2,5,7),(2,5,6),(2,4,7),(2,4,6)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 1 5 2)) (.alt (.tie 1 5 3) (.alt (.tie 1 5 4) (.cut 4 (.alt (.alt (.tie 1 4 2) (.tie 1 4 3)) (.alt (.tie 4 5 2) (.cut 0 (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.tie 0 4 4))) (.pack [(3,4,8),(2,4,8),(4,6,8),(4,6,7),(3,4,7),(2,4,7)])))) (.alt (.pack [(6,7,8),(5,6,7),(5,6,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 1 3 3) (.tie 3 5 2))) (.alt (.pack [(1,2,5),(4,6,8),(4,6,7),(5,6,7)]) (.cut 2 (.alt (.tie 1 2 3) (.tie 2 5 2)) (.pack [(4,5,6)]))))))))) (.alt (.pack [(6,7,8),(4,6,7),(4,6,8),(3,4,6),(2,4,6),(1,7,8)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 1 4 2) (.cut 0 (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.cut 3 (.tie 3 4 2) (.pack [(5,6,8),(4,6,7)])))) (.pack [(3,4,6),(2,4,6),(4,6,7)])))) (.alt (.pack [(6,7,8)]) (.cut 3 (.cut 2 (.tie 2 3 2) (.pack [(0,1,3)])) (.pack [(0,1,2)]))))))) (.alt (.pack [(3,5,8),(2,5,8),(0,3,4),(0,2,4),(5,6,7),(3,5,7),(2,5,7),(5,6,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 3 2)) (.alt (.tie 2 3 3) (.alt (.tie 2 3 4) (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(5,6,7),(5,6,8)])) (.pack [(4,6,7),(4,6,8)]))))) (.alt (.pack [(0,3,4),(1,3,5),(3,5,8),(5,6,8),(5,6,7),(4,6,8),(4,6,7),(3,5,7)]) (.cut 7 (.alt (.tie 3 7 2) (.cut 4 (.tie 4 7 2) (.pack [(6,7,8)]))) (.pack [(4,6,8)]))))) (.alt (.pack [(0,2,4),(1,2,5),(5,6,7),(2,5,8),(5,6,8),(4,6,8),(4,6,7),(2,5,7)]) (.cut 7 (.cut 4 (.tie 4 7 2) (.pack [(6,7,8)])) (.pack [(4,6,8)]))))))
theorem a0274 : certify 412976 t0274 = true := by decide +kernel
#print axioms a0274
end Formal384b.Q13NineWord
