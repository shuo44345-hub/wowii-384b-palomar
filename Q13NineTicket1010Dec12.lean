module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t1010 : Ticket := .alt (.pack [(6,7,8),(3,4,5),(0,1,2),(2,4,5),(0,1,3),(5,7,8),(4,7,8),(1,7,8),(0,7,8)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 2) (.tie 2 3 3)) (.alt (.pack [(3,4,5),(0,1,3)]) (.cut 7 (.tie 3 7 3) (.pack [(3,4,5),(0,1,3)])))) (.alt (.pack [(2,4,5),(0,1,2)]) (.cut 8 (.cut 7 (.cut 2 (.tie 2 7 3) (.pack [(5,6,7),(4,5,7)])) (.pack [(2,4,5),(0,1,2)])) (.pack [(2,4,5),(0,1,2)]))))
theorem a1010 : certify 1576760 t1010 = true := by decide +kernel
#print axioms a1010
def t1011 : Ticket := .alt (.pack [(6,7,8),(5,7,8),(4,7,8),(1,7,8),(0,7,8)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.cut 5 (.alt (.tie 2 5 4) (.cut 4 (.alt (.tie 2 4 4) (.tie 4 5 5)) (.pack [(3,5,6),(5,7,8)]))) (.pack [(3,4,6),(4,7,8)])))) (.pack [(3,4,5),(0,1,3)])) (.pack [(2,4,5),(1,6,8)]))
theorem a1011 : certify 1593144 t1011 = true := by decide +kernel
#print axioms a1011
def t1012 : Ticket := .alt (.pack [(6,7,8),(1,7,8),(0,7,8),(5,7,8),(4,7,8),(1,3,6),(1,2,6),(3,4,5),(2,4,5)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 2) (.tie 2 3 3)) (.pack [(1,3,6),(3,4,5)])) (.pack [(1,2,6),(2,4,5)]))
theorem a1012 : certify 1576761 t1012 = true := by decide +kernel
#print axioms a1012
def t1013 : Ticket := .alt (.pack [(1,3,6),(2,4,5),(0,7,8),(3,4,5),(0,2,8),(0,2,7),(1,2,8)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.cut 1 (.alt (.tie 1 3 2) (.cut 7 (.alt (.tie 2 7 4) (.alt (.tie 3 7 3) (.cut 6 (.alt (.tie 6 7 5) (.cut 5 (.alt (.tie 3 5 3) (.alt (.tie 5 6 5) (.cut 4 (.tie 3 4 3) (.pack [(1,2,8),(1,2,7)])))) (.alt (.pack [(1,2,8),(1,2,7)]) (.cut 4 (.alt (.tie 3 4 3) (.tie 4 6 5)) (.alt (.pack [(1,2,8),(1,2,7)]) (.cut 0 (.cut 8 (.cap 6 [(0,6,0),(1,2,0),(2,4,0),(3,3,0),(4,5,0),(5,5,0),(6,5,0)]) (.alt (.pack [(1,3,6)]) (.fee 8 (.crowded [0, 1, 2, 3, 6, 7]) (.fee 5 (.crowded [0, 1, 2, 3, 6, 7]) (.fee 4 (.crowded [0, 1, 2, 3, 6, 7]) (.cap 7 [(0,6,0),(1,2,0),(2,4,0),(3,3,0),(4,5,1),(5,5,1),(6,5,0),(7,7,0)])))))) (.pack [(1,2,8),(1,2,7)]))))))) (.alt (.pack [(1,7,8)]) (.cut 0 (.tie 0 2 4) (.pack [(1,7,8)])))))) (.alt (.pack [(1,3,6)]) (.cut 8 (.cut 6 (.cut 5 (.alt (.tie 3 5 3) (.alt (.tie 5 6 5) (.cut 4 (.tie 3 4 3) (.pack [(1,2,7)])))) (.alt (.pack [(1,2,7)]) (.cut 4 (.alt (.tie 3 4 3) (.tie 4 6 5)) (.alt (.pack [(1,2,7)]) (.cut 0 (.fee 7 (.crowded [0, 1, 2, 3, 6, 8]) (.fee 5 (.crowded [0, 1, 2, 3, 6, 8]) (.fee 4 (.crowded [0, 1, 2, 3, 6, 8]) (.cap 7 [(0,6,0),(1,2,0),(2,4,0),(3,3,0),(4,5,1),(5,5,1),(6,5,0),(8,7,0)])))) (.pack [(1,2,7)])))))) (.pack [(1,7,8)])) (.pack [(1,3,6)]))))) (.pack [(0,7,8)])))) (.alt (.pack [(3,4,5)]) (.cut 7 (.tie 3 7 3) (.pack [(1,3,6)])))) (.pack [(2,4,5),(1,6,7)]))
theorem a1013 : certify 1592121 t1013 = true := by decide +kernel
#print axioms a1013
def t1014 : Ticket := .pack [(6,7,8),(1,3,6),(0,3,6)]
theorem a1014 : certify 1593145 t1014 = true := by decide +kernel
#print axioms a1014
def t1015 : Ticket := .pack [(0,1,3),(6,7,8),(5,6,7),(2,6,7),(1,2,7)]
theorem a1015 : certify 1593146 t1015 = true := by decide +kernel
#print axioms a1015
def t1016 : Ticket := .pack [(0,3,6),(1,2,7),(1,2,8),(1,7,8)]
theorem a1016 : certify 1593115 t1016 = true := by decide +kernel
#print axioms a1016
def t1017 : Ticket := .pack [(1,3,6),(6,7,8)]
theorem a1017 : certify 1593147 t1017 = true := by decide +kernel
#print axioms a1017
end Formal384b.Q13NineWord
