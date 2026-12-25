module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0001 : Ticket := .alt (.pack [(0,4,8),(4,5,6),(3,7,8),(0,7,8)]) (.cut 7 (.cut 4 (.tie 4 7 3) (.pack [(5,6,7)])) (.pack [(4,5,6)]))
theorem a0001 : certify 259888 t0001 = true := by decide +kernel
#print axioms a0001
def t0002 : Ticket := .alt (.pack [(0,1,2),(2,5,6),(1,4,6),(5,6,7),(4,6,7),(6,7,8),(2,3,5),(5,6,8),(4,6,8),(3,4,8),(3,5,8),(2,5,8),(1,4,8)]) (.cut 0 (.cut 2 (.alt (.tie 0 2 2) (.alt (.tie 0 2 3) (.cut 1 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.cut 7 (.alt (.tie 1 7 3) (.tie 2 7 3)) (.pack [(0,1,2)]))))) (.pack [(0,3,4),(4,6,7)])))) (.alt (.pack [(0,3,5),(5,6,7),(5,6,8)]) (.cut 7 (.tie 0 7 3) (.pack [(5,6,8)])))) (.pack [(2,3,5),(1,2,7),(1,3,4),(1,2,8)]))
theorem a0002 : certify 417464 t0002 = true := by decide +kernel
#print axioms a0002
def t0003 : Ticket := .pack [(2,3,5),(0,1,4),(6,7,8),(5,6,7),(4,6,7)]
theorem a0003 : certify 448116 t0003 = true := by decide +kernel
#print axioms a0003
def t0004 : Ticket := .alt (.pack [(4,5,6),(3,5,6),(1,4,6),(5,6,7),(4,6,7),(2,5,6),(0,4,6),(1,3,8),(5,6,8),(4,6,8),(0,2,8),(1,2,8),(0,3,8),(1,3,7),(1,2,7),(0,3,7),(0,2,7)]) (.cut 6 (.cut 5 (.alt (.alt (.tie 5 6 2) (.tie 5 6 3)) (.alt (.tie 5 6 4) (.cut 4 (.alt (.alt (.tie 4 5 3) (.tie 4 6 2)) (.alt (.tie 4 6 3) (.tie 4 6 4))) (.pack [(5,6,7),(1,3,8),(0,2,8),(1,3,7),(6,7,8),(5,6,8),(1,2,7)])))) (.alt (.pack [(4,6,7),(1,3,8),(1,3,7),(0,2,8),(0,2,7),(3,6,7),(3,6,8),(6,7,8),(4,6,8)]) (.cut 4 (.tie 4 6 2) (.pack [(6,7,8)])))) (.pack [(3,5,7),(3,5,8),(1,4,8),(2,5,8),(0,4,8),(1,4,7),(2,5,7),(0,4,7)]))
theorem a0004 : certify 450097 t0004 = true := by decide +kernel
#print axioms a0004
def t0005 : Ticket := .alt (.pack [(4,5,6),(5,6,7),(3,5,8),(4,6,8),(1,7,8),(2,7,8),(5,6,8),(3,5,7),(3,4,6),(3,5,6),(3,4,5)]) (.cut 8 (.cut 7 (.tie 7 8 5) (.pack [(4,6,8),(3,5,8)])) (.pack [(4,6,7),(3,5,7)]))
theorem a0005 : certify 454448 t0005 = true := by decide +kernel
#print axioms a0005
end Formal384b.Q13NineWord
