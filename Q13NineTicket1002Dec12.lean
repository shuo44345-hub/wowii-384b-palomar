module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t1002 : Ticket := .alt (.pack [(0,7,8),(0,1,5),(1,7,8),(1,6,8)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(1,6,8)])) (.pack [(1,6,7)]))
theorem a1002 : certify 1575407 t1002 = true := by decide +kernel
#print axioms a1002
def t1003 : Ticket := .pack [(1,7,8),(3,6,7),(0,1,5)]
theorem a1003 : certify 1576431 t1003 = true := by decide +kernel
#print axioms a1003
def t1004 : Ticket := .alt (.pack [(1,7,8),(2,7,8),(0,6,8),(0,6,7),(3,4,6),(3,6,8),(0,7,8),(3,6,7),(1,6,8),(1,6,7),(3,7,8),(1,2,8),(1,3,6)]) (.cut 5 (.cut 3 (.alt (.tie 3 5 3) (.cut 2 (.alt (.tie 2 3 5) (.alt (.tie 2 5 3) (.cut 1 (.alt (.alt (.tie 1 2 4) (.tie 1 2 9)) (.alt (.tie 1 3 4) (.cut 0 (.alt (.alt (.tie 0 1 4) (.tie 0 1 6)) (.alt (.tie 0 2 4) (.tie 0 3 4))) (.pack [(1,6,7)])))) (.alt (.pack [(0,6,7),(0,7,8),(0,6,8)]) (.cut 0 (.alt (.tie 0 2 4) (.alt (.tie 0 2 9) (.tie 0 3 4))) (.alt (.pack [(3,6,8)]) (.cut 7 (.cut 6 (.tie 6 7 5) (.pack [(0,1,5)])) (.pack [(3,6,8)])))))))) (.alt (.pack [(3,4,5)]) (.cut 6 (.alt (.tie 5 6 2) (.cut 7 (.tie 6 7 5) (.pack [(3,6,8)]))) (.pack [(1,7,8),(0,1,5)]))))) (.alt (.pack [(2,4,5),(1,6,8)]) (.cut 7 (.tie 5 7 2) (.pack [(1,6,8)])))) (.pack [(3,4,6),(1,2,7),(1,2,8)]))
theorem a1004 : certify 1591759 t1004 = true := by decide +kernel
#print axioms a1004
def t1005 : Ticket := .pack [(0,7,8),(0,1,5),(1,7,8),(1,6,8)]
theorem a1005 : certify 1591791 t1005 = true := by decide +kernel
#print axioms a1005
def t1006 : Ticket := .pack [(0,1,5)]
theorem a1006 : certify 1592815 t1006 = true := by decide +kernel
#print axioms a1006
def t1007 : Ticket := .alt (.pack [(1,6,8),(1,6,7),(0,6,7),(3,4,6),(0,7,8),(1,7,8),(0,6,8),(6,7,8)]) (.cut 5 (.cut 4 (.cut 1 (.tie 1 4 4) (.pack [(0,7,8)])) (.pack [(1,3,5)])) (.pack [(3,4,8)]))
theorem a1007 : certify 1722831 t1007 = true := by decide +kernel
#print axioms a1007
def t1008 : Ticket := .pack [(1,5,6),(4,6,7)]
theorem a1008 : certify 1722863 t1008 = true := by decide +kernel
#print axioms a1008
def t1009 : Ticket := .pack [(6,7,8)]
theorem a1009 : certify 1723887 t1009 = true := by decide +kernel
#print axioms a1009
end Formal384b.Q13NineWord
