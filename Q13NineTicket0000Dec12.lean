module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 400000
set_option maxRecDepth 16000
def t0000 : Ticket := .alt (.pack [(4,5,6),(3,5,8),(2,4,8),(3,5,7),(2,7,8),(3,7,8),(1,7,8),(2,4,7),(3,6,7),(2,6,7),(1,3,5),(0,3,5),(0,1,3),(0,1,2)]) (.cut 3 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 3 5 3) (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 2 (.tie 2 4 3) (.pack [(1,7,8)])))) (.pack [(2,7,8),(2,6,7)])))) (.alt (.pack [(3,7,8),(3,6,7)]) (.cut 7 (.cut 4 (.tie 4 7 3) (.pack [(2,7,8)])) (.pack [(2,4,8)])))) (.pack [(0,1,2)]))
theorem a0000 : certify 192312 t0000 = true := by decide +kernel
#print axioms a0000
end Formal384b.Q13NineWord
