module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0030 : Ticket := .pack [(0,4,6),(4,6,7),(4,5,6),(1,5,7),(4,6,8),(1,5,8),(4,5,8)]
theorem a0030 : certify 1307952 t0030 = true := by decide +kernel
#print axioms a0030
def t0031 : Ticket := .alt (.pack [(6,7,8),(5,7,8),(5,6,8),(5,6,7),(4,5,8),(3,5,8),(2,6,8),(1,6,8),(4,5,7),(3,5,7),(2,6,7),(1,6,7)]) (.cut 4 (.cut 2 (.alt (.tie 2 4 2) (.cut 0 (.alt (.tie 0 2 3) (.alt (.tie 0 4 3) (.cut 3 (.alt (.tie 0 3 3) (.tie 2 3 2)) (.pack [(4,5,6)])))) (.pack [(3,4,6)]))) (.pack [(1,5,6)])) (.pack [(3,5,6)]))
theorem a0031 : certify 1400240 t0031 = true := by decide +kernel
#print axioms a0031
def t0032 : Ticket := .pack [(3,4,6),(5,7,8),(5,6,7)]
theorem a0032 : certify 1400488 t0032 = true := by decide +kernel
#print axioms a0032
def t0033 : Ticket := .alt (.pack [(0,2,4),(0,1,3),(4,6,7),(3,6,7)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 8) (.cut 4 (.cut 2 (.alt (.tie 2 4 3) (.cut 3 (.cut 1 (.tie 1 3 3) (.pack [(3,5,6)])) (.pack [(1,5,6)]))) (.pack [(4,5,6)])) (.pack [(2,5,6)]))) (.pack [(0,2,4),(0,1,3)])) (.pack [(0,2,4),(0,1,3)]))
theorem a0033 : certify 1428848 t0033 = true := by decide +kernel
#print axioms a0033
def t0034 : Ticket := .alt (.pack [(0,1,3),(2,4,6),(0,2,5),(3,6,7),(4,6,7),(2,5,7)]) (.cut 8 (.cut 7 (.cut 3 (.tie 3 7 2) (.pack [(6,7,8)])) (.pack [(2,4,6)])) (.pack [(3,6,7)]))
theorem a0034 : certify 1429096 t0034 = true := by decide +kernel
#print axioms a0034
def t0035 : Ticket := .pack [(0,1,3),(2,4,6),(4,6,7),(2,5,7),(4,6,8),(2,4,8),(2,4,7),(3,6,8)]
theorem a0035 : certify 1429282 t0035 = true := by decide +kernel
#print axioms a0035
def t0036 : Ticket := .alt (.pack [(0,2,5),(4,6,7),(4,6,8),(3,6,7),(6,7,8),(3,6,8),(1,4,8),(1,3,8),(5,6,7),(1,4,7),(1,3,7),(5,7,8)]) (.cut 0 (.cut 2 (.alt (.tie 0 2 3) (.cut 7 (.alt (.alt (.tie 0 7 3) (.tie 2 7 2)) (.alt (.tie 2 7 5) (.cut 4 (.alt (.tie 2 4 4) (.alt (.tie 4 7 4) (.cut 3 (.alt (.alt (.tie 2 3 4) (.tie 3 4 4)) (.alt (.tie 3 4 6) (.tie 3 7 4))) (.pack [(1,4,6)])))) (.alt (.pack [(1,3,6),(3,6,8),(1,3,8)]) (.cut 8 (.alt (.tie 2 8 4) (.tie 7 8 4)) (.pack [(1,3,6)])))))) (.alt (.pack [(0,2,5)]) (.cut 5 (.alt (.tie 0 5 2) (.cut 8 (.alt (.tie 5 8 9) (.cut 4 (.tie 4 5 4) (.pack [(3,6,7)]))) (.pack [(0,2,5)]))) (.pack [(6,7,8),(0,4,8),(0,2,8)]))))) (.alt (.pack [(0,5,7),(0,4,5),(1,4,8),(0,5,8)]) (.cut 6 (.tie 0 6 2) (.pack [(1,4,8)])))) (.pack [(1,2,4),(5,6,7)]))
theorem a0036 : certify 1433121 t0036 = true := by decide +kernel
#print axioms a0036
def t0037 : Ticket := .pack [(0,1,2),(3,4,6),(3,5,7),(4,6,7),(0,5,6)]
theorem a0037 : certify 1470220 t0037 = true := by decide +kernel
#print axioms a0037
end Formal384b.Q13NineWord
