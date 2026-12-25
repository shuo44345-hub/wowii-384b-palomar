module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0038 : Ticket := .pack [(4,5,6),(3,5,7),(3,5,8),(6,7,8),(5,7,8),(3,4,6)]
theorem a0038 : certify 1498672 t0038 = true := by decide +kernel
#print axioms a0038
def t0039 : Ticket := .alt (.pack [(0,5,6),(4,6,7),(4,6,8),(2,3,8),(1,4,8),(1,3,8),(2,4,8),(0,6,8),(0,5,8),(3,5,7),(3,5,8),(0,2,8),(0,1,8),(2,7,8),(1,7,8),(6,7,8),(5,7,8),(2,4,6),(0,6,7),(0,5,7)]) (.cut 0 (.cut 2 (.alt (.tie 0 2 3) (.alt (.tie 0 2 5) (.cut 1 (.alt (.alt (.alt (.tie 0 1 3) (.tie 0 1 5)) (.alt (.tie 1 2 3) (.tie 1 2 4))) (.alt (.alt (.tie 1 2 5) (.tie 1 2 6)) (.alt (.tie 1 2 7) (.cut 4 (.alt (.alt (.alt (.tie 0 4 2) (.tie 0 4 3)) (.alt (.tie 0 4 5) (.alt (.tie 0 4 6) (.tie 1 4 3)))) (.alt (.alt (.tie 1 4 4) (.alt (.tie 1 4 5) (.tie 2 4 3))) (.alt (.tie 2 4 4) (.alt (.tie 2 4 5) (.cut 6 (.alt (.alt (.tie 1 6 3) (.tie 1 6 5)) (.alt (.tie 2 6 3) (.tie 2 6 5))) (.pack [(2,7,8),(2,4,7),(1,7,8),(1,4,7)])))))) (.alt (.pack [(0,2,6),(0,1,6),(6,7,8),(0,6,8),(2,3,8),(1,3,8)]) (.cut 6 (.alt (.tie 0 6 3) (.alt (.tie 1 6 4) (.tie 2 6 4))) (.pack [(0,5,7),(0,5,8)]))))))) (.alt (.pack [(2,3,4),(4,6,7),(2,4,8),(2,3,8),(4,6,8),(3,5,7)]) (.cut 4 (.alt (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.tie 0 4 5))) (.alt (.tie 2 4 3) (.alt (.tie 2 4 4) (.cut 8 (.tie 4 8 5) (.pack [(2,3,4)]))))) (.alt (.pack [(0,1,6),(2,3,8)]) (.cut 8 (.tie 2 8 4) (.pack [(2,3,4)])))))))) (.alt (.pack [(1,3,4),(4,6,7),(1,4,8),(1,3,8),(4,6,8),(3,5,7)]) (.cut 4 (.alt (.alt (.tie 0 4 2) (.tie 0 4 3)) (.alt (.tie 0 4 5) (.cut 1 (.alt (.alt (.tie 0 1 3) (.tie 1 4 3)) (.alt (.tie 1 4 4) (.cut 8 (.tie 4 8 5) (.pack [(1,3,4)])))) (.pack [(2,3,4),(4,6,8)])))) (.alt (.pack [(0,2,6),(1,3,8)]) (.cut 3 (.tie 0 3 2) (.pack [(1,4,8)])))))) (.alt (.pack [(5,6,7),(2,4,6),(1,3,5),(2,3,5),(1,4,6)]) (.cut 8 (.cut 7 (.tie 7 8 6) (.pack [(5,6,8)])) (.pack [(5,6,7)]))))
theorem a0039 : certify 1500748 t0039 = true := by decide +kernel
#print axioms a0039
def t0040 : Ticket := .pack [(1,2,4),(0,3,5),(6,7,8),(4,6,7)]
theorem a0040 : certify 1500810 t0040 = true := by decide +kernel
#print axioms a0040
def t0041 : Ticket := .pack [(4,5,6),(4,6,7),(6,7,8),(5,6,7),(0,2,4),(4,6,8),(3,4,6)]
theorem a0041 : certify 1502512 t0041 = true := by decide +kernel
#print axioms a0041
def t0042 : Ticket := .pack [(3,5,6),(4,6,7),(6,7,8),(3,5,7),(3,5,8),(3,4,6)]
theorem a0042 : certify 1504432 t0042 = true := by decide +kernel
#print axioms a0042
def t0043 : Ticket := .pack [(3,4,6),(5,6,7),(4,6,7),(6,7,8),(3,4,5)]
theorem a0043 : certify 1535272 t0043 = true := by decide +kernel
#print axioms a0043
def t0044 : Ticket := .pack [(3,4,6),(5,6,7),(4,6,7),(6,7,8),(1,4,5),(4,6,8),(3,4,8)]
theorem a0044 : certify 1537192 t0044 = true := by decide +kernel
#print axioms a0044
def t0045 : Ticket := .pack [(5,6,7),(4,6,7),(6,7,8),(3,4,6)]
theorem a0045 : certify 1562160 t0045 = true := by decide +kernel
#print axioms a0045
end Formal384b.Q13NineWord
