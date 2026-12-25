module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0760 : Ticket := .alt (.pack [(6,7,8),(3,7,8),(0,7,8),(2,3,8),(2,7,8),(2,3,7),(3,6,7),(0,3,7),(3,6,8),(0,3,8),(1,7,8),(1,6,8),(1,4,6)]) (.cut 1 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 1 5 2) (.cut 0 (.tie 0 1 2) (.pack [(3,7,8)])))) (.alt (.pack [(2,3,8),(2,3,7)]) (.cut 6 (.tie 1 6 2) (.pack [(3,7,8),(2,7,8)])))) (.pack [(4,6,7),(4,6,8)]))
theorem a0760 : certify 1196270 t0760 = true := by decide +kernel
#print axioms a0760
def t0761 : Ticket := .alt (.pack [(0,6,7),(6,7,8),(0,1,5),(3,7,8),(1,7,8),(0,6,8),(2,6,7),(2,3,8),(4,6,8),(3,4,6),(2,6,8),(2,4,6),(0,1,8),(2,3,7),(3,6,7),(2,3,4),(0,3,6),(0,1,7)]) (.cut 1 (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 1 4 2) (.cut 6 (.tie 1 6 2) (.pack [(1,7,8)])))) (.alt (.pack [(3,6,8),(3,6,7),(2,6,7),(2,3,7),(2,6,8),(2,3,8)]) (.cut 0 (.alt (.tie 0 1 2) (.cut 7 (.tie 0 7 2) (.pack [(4,6,8)]))) (.pack [(1,7,8),(6,7,8)])))) (.alt (.pack [(0,6,7),(6,7,8),(4,6,7)]) (.cut 8 (.cut 7 (.cut 6 (.tie 6 7 2) (.pack [(3,7,8)])) (.pack [(4,6,8)])) (.pack [(0,6,7)]))))
theorem a0761 : certify 1197262 t0761 = true := by decide +kernel
#print axioms a0761
def t0762 : Ticket := .alt (.pack [(6,7,8),(0,6,7),(1,7,8),(2,3,8),(0,1,8)]) (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(3,6,8)])) (.pack [(0,1,8)]))
theorem a0762 : certify 1197294 t0762 = true := by decide +kernel
#print axioms a0762
end Formal384b.Q13NineWord
