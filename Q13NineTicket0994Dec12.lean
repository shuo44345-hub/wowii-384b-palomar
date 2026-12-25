module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0994 : Ticket := .alt (.pack [(3,7,8),(0,1,6),(3,6,8),(3,6,7),(1,7,8),(0,7,8),(4,7,8),(4,6,8),(4,6,7),(2,7,8),(2,6,8)]) (.cut 6 (.cut 5 (.cut 1 (.alt (.tie 1 5 3) (.cut 4 (.alt (.tie 1 4 2) (.cut 0 (.tie 0 4 2) (.pack [(3,6,8),(3,6,7)]))) (.pack [(3,7,8),(2,7,8)]))) (.pack [(0,6,8),(0,6,7)])) (.pack [(0,1,6)])) (.pack [(0,1,5)]))
theorem a0994 : certify 1722830 t0994 = true := by decide +kernel
#print axioms a0994
def t0995 : Ticket := .pack [(0,1,5),(1,6,7),(4,6,7)]
theorem a0995 : certify 1722862 t0995 = true := by decide +kernel
#print axioms a0995
def t0996 : Ticket := .pack [(6,7,8)]
theorem a0996 : certify 1723886 t0996 = true := by decide +kernel
#print axioms a0996
def t0997 : Ticket := .pack [(1,6,7)]
theorem a0997 : certify 675311 t0997 = true := by decide +kernel
#print axioms a0997
def t0998 : Ticket := .alt (.pack [(1,6,8),(1,6,7),(0,7,8),(3,4,6),(0,6,7),(0,6,8),(0,1,6),(1,7,8)]) (.cut 5 (.cut 4 (.cut 3 (.cut 2 (.tie 2 3 9) (.pack [(3,4,5)])) (.pack [(2,4,5)])) (.pack [(1,3,5)])) (.pack [(3,4,8)]))
theorem a0998 : certify 1198543 t0998 = true := by decide +kernel
#print axioms a0998
def t0999 : Ticket := .pack [(0,7,8),(1,6,7),(3,4,6),(1,7,8),(1,6,8)]
theorem a0999 : certify 1198575 t0999 = true := by decide +kernel
#print axioms a0999
def t1000 : Ticket := .pack [(0,1,5)]
theorem a1000 : certify 1199599 t1000 = true := by decide +kernel
#print axioms a1000
def t1001 : Ticket := .alt (.pack [(1,7,8),(1,3,6),(3,4,7),(0,7,8),(3,6,8),(1,6,8),(1,6,7),(2,7,8),(3,7,8),(3,6,7),(2,6,8),(0,6,8),(2,6,7),(0,6,7),(0,2,6),(1,3,5),(3,4,8),(2,4,7),(1,5,8),(0,5,8)]) (.cut 5 (.cut 3 (.alt (.tie 3 5 3) (.cut 2 (.alt (.alt (.tie 2 3 3) (.alt (.tie 2 3 4) (.tie 2 3 5))) (.alt (.tie 2 3 6) (.alt (.tie 2 5 3) (.cut 6 (.alt (.alt (.tie 2 6 3) (.alt (.tie 2 6 4) (.tie 2 6 5))) (.alt (.alt (.tie 3 6 3) (.tie 3 6 4)) (.alt (.tie 3 6 5) (.tie 5 6 2)))) (.alt (.pack [(1,7,8),(0,7,8),(0,1,5)]) (.cut 4 (.alt (.alt (.tie 2 4 4) (.tie 3 4 4)) (.alt (.tie 4 5 2) (.cut 1 (.alt (.alt (.tie 1 2 4) (.tie 1 3 4)) (.alt (.tie 1 4 4) (.cut 7 (.alt (.tie 2 7 5) (.tie 3 7 5)) (.pack [(0,1,5)])))) (.alt (.pack [(0,7,8),(3,7,8),(2,7,8)]) (.cut 7 (.alt (.tie 2 7 5) (.tie 3 7 5)) (.pack [(0,1,5)])))))) (.pack [(1,3,5),(1,2,5)]))))))) (.alt (.pack [(3,4,5)]) (.cut 4 (.alt (.tie 4 5 2) (.cut 7 (.tie 4 7 4) (.pack [(3,6,8)]))) (.pack [(3,7,8),(3,6,8)]))))) (.alt (.pack [(2,4,5),(2,6,8),(2,6,7),(1,7,8)]) (.cut 2 (.alt (.tie 2 5 3) (.cut 4 (.alt (.tie 4 5 2) (.cut 7 (.tie 4 7 4) (.pack [(2,6,8)]))) (.pack [(2,7,8),(2,6,8)]))) (.pack [(3,4,5),(1,7,8)])))) (.alt (.pack [(1,3,6),(1,2,6),(3,4,7),(2,4,7),(3,4,8),(2,4,8)]) (.cut 7 (.cut 6 (.cut 3 (.cut 2 (.tie 2 3 4) (.pack [(3,4,8)])) (.pack [(2,4,8)])) (.pack [(3,4,7)])) (.pack [(1,3,6),(0,3,6)]))))
theorem a1001 : certify 1575375 t1001 = true := by decide +kernel
#print axioms a1001
end Formal384b.Q13NineWord
