module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0357 : Ticket := .alt (.pack [(1,4,5),(0,2,3),(6,7,8),(3,5,8),(2,4,8),(0,1,6)]) (.cut 8 (.cut 7 (.cut 5 (.alt (.tie 5 7 3) (.alt (.tie 5 8 5) (.cut 4 (.alt (.tie 4 7 3) (.tie 4 8 5)) (.alt (.pack [(3,5,7)]) (.cut 3 (.tie 3 7 3) (.pack [(5,7,8)])))))) (.alt (.pack [(3,6,7)]) (.cut 3 (.alt (.tie 3 7 3) (.cut 2 (.tie 2 7 3) (.pack [(4,7,8)]))) (.pack [(5,6,7)])))) (.pack [(1,4,5),(0,2,3)])) (.pack [(0,1,6)]))
theorem a0357 : certify 1761496 t0357 = true := by decide +kernel
#print axioms a0357
end Formal384b.Q13NineWord
