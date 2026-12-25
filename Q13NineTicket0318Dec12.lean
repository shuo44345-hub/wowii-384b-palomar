module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0318 : Ticket := .alt (.pack [(3,5,6),(3,5,8),(4,6,8),(4,6,7),(5,6,7),(3,5,7),(3,7,8),(5,6,8),(3,4,8),(1,5,8),(6,7,8),(1,4,5),(3,4,6),(4,5,6),(1,5,7),(0,1,4),(2,3,7),(1,5,6)]) (.cut 1 (.cut 7 (.alt (.tie 1 7 2) (.alt (.tie 1 7 3) (.cut 2 (.alt (.alt (.tie 1 2 3) (.tie 2 7 2)) (.alt (.tie 2 7 4) (.cut 5 (.alt (.alt (.tie 1 5 3) (.alt (.tie 2 5 3) (.tie 2 5 4))) (.alt (.tie 5 7 2) (.alt (.tie 5 7 4) (.cut 6 (.alt (.tie 2 6 5) (.tie 6 7 3)) (.pack [(3,5,7),(1,5,7)]))))) (.pack [(3,7,8),(6,7,8)])))) (.alt (.pack [(0,1,4),(3,5,8)]) (.cut 5 (.tie 5 7 2) (.pack [(3,7,8)])))))) (.alt (.pack [(3,5,6),(4,6,8),(5,6,8)]) (.cut 3 (.tie 1 3 2) (.pack [(5,6,8)])))) (.pack [(0,4,6),(4,5,6),(2,3,5),(3,5,8),(0,4,8)]))
theorem a0318 : certify 455856 t0318 = true := by decide +kernel
#print axioms a0318
def t0319 : Ticket := .pack [(4,6,8),(3,7,8),(4,5,6),(5,6,7),(3,4,6)]
theorem a0319 : certify 513584 t0319 = true := by decide +kernel
#print axioms a0319
end Formal384b.Q13NineWord
