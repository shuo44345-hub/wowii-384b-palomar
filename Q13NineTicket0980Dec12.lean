module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0980 : Ticket := .pack [(6,7,8),(0,4,6),(0,7,8),(0,1,8)]
theorem a0980 : certify 1199478 t0980 = true := by decide +kernel
#print axioms a0980
def t0981 : Ticket := .alt (.pack [(0,4,6),(2,7,8),(1,3,5),(1,3,8),(1,6,8),(0,1,8),(1,6,7),(0,1,7)]) (.cut 6 (.cut 5 (.alt (.tie 5 6 2) (.cut 0 (.tie 0 5 2) (.pack [(3,7,8)]))) (.pack [(1,3,8)])) (.pack [(3,7,8),(0,7,8)]))
theorem a0981 : certify 1199447 t0981 = true := by decide +kernel
#print axioms a0981
def t0982 : Ticket := .pack [(6,7,8),(1,6,7),(3,7,8)]
theorem a0982 : certify 1199479 t0982 = true := by decide +kernel
#print axioms a0982
def t0983 : Ticket := .pack [(3,4,8),(1,6,8),(0,2,8),(2,4,8),(2,7,8),(2,4,7)]
theorem a0983 : certify 674286 t0983 = true := by decide +kernel
#print axioms a0983
def t0984 : Ticket := .pack [(0,1,5),(3,4,8)]
theorem a0984 : certify 675310 t0984 = true := by decide +kernel
#print axioms a0984
def t0985 : Ticket := .alt (.pack [(3,7,8),(0,1,6),(2,7,8),(1,7,8),(4,6,8),(0,7,8),(4,6,7),(1,3,5),(0,3,5),(3,4,8),(4,7,8)]) (.cut 5 (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 6 (.alt (.alt (.tie 4 6 3) (.tie 4 6 4)) (.alt (.tie 5 6 2) (.cut 1 (.alt (.alt (.tie 1 5 3) (.tie 1 6 3)) (.alt (.tie 1 6 4) (.cut 0 (.alt (.tie 0 1 4) (.tie 0 1 5)) (.pack [(1,6,8),(1,6,7)])))) (.pack [(0,6,8),(0,6,7)])))) (.pack [(0,1,5)])))) (.alt (.pack [(3,6,8),(3,6,7),(3,7,8)]) (.cut 1 (.alt (.tie 1 5 2) (.alt (.tie 1 5 3) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 1 4) (.tie 0 5 2))) (.pack [(1,6,8),(3,6,8)])))) (.pack [(0,6,8),(0,6,7)])))) (.pack [(0,1,6),(3,4,8)]))
theorem a0985 : certify 1198542 t0985 = true := by decide +kernel
#print axioms a0985
def t0986 : Ticket := .alt (.pack [(0,1,5),(3,7,8),(4,6,8),(4,6,7)]) (.cut 5 (.cut 1 (.tie 1 5 3) (.pack [(0,7,8)])) (.pack [(3,4,6)]))
theorem a0986 : certify 1198574 t0986 = true := by decide +kernel
#print axioms a0986
def t0987 : Ticket := .pack [(0,1,5),(4,6,8),(6,7,8)]
theorem a0987 : certify 1199598 t0987 = true := by decide +kernel
#print axioms a0987
end Formal384b.Q13NineWord
