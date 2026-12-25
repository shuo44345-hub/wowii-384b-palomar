module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0062 : Ticket := .alt (.pack [(0,3,5),(4,7,8),(4,5,7),(6,7,8),(4,5,8),(3,6,8),(3,6,7),(2,4,7),(1,3,6),(2,7,8),(1,6,8)]) (.cut 5 (.cut 1 (.alt (.tie 1 5 2) (.cut 0 (.tie 0 1 3) (.pack [(1,3,6)]))) (.pack [(3,4,6),(4,6,7)])) (.pack [(3,6,8),(3,6,7),(0,3,7)]))
theorem a0062 : certify 1895080 t0062 = true := by decide +kernel
#print axioms a0062
def t0063 : Ticket := .alt (.pack [(3,5,6),(4,7,8),(1,6,8),(6,7,8),(3,5,8),(3,6,8),(5,7,8),(3,6,7),(3,5,7),(2,3,5),(4,6,7)]) (.cut 4 (.cut 2 (.alt (.tie 2 4 3) (.cut 1 (.alt (.tie 1 2 3) (.alt (.tie 1 4 3) (.cut 0 (.alt (.tie 0 1 2) (.alt (.tie 0 2 3) (.tie 0 4 3))) (.pack [(4,5,7),(2,3,5)])))) (.pack [(4,6,7),(2,3,6)]))) (.pack [(0,1,4)])) (.pack [(0,1,2)]))
theorem a0063 : certify 1897124 t0063 = true := by decide +kernel
#print axioms a0063
def t0064 : Ticket := .pack [(2,3,6),(5,7,8),(5,6,7)]
theorem a0064 : certify 1946724 t0064 = true := by decide +kernel
#print axioms a0064
def t0065 : Ticket := .alt (.pack [(3,6,8),(3,6,7),(2,6,8),(2,6,7),(6,7,8),(1,5,8),(0,4,8),(1,5,7),(0,4,7),(3,7,8),(2,7,8),(1,3,8),(1,3,7),(1,2,8),(1,2,7),(1,4,8),(1,4,7),(5,6,7),(0,5,8),(0,5,7),(0,3,8),(0,3,7),(0,2,8),(0,2,7)]) (.cut 1 (.cut 0 (.alt (.alt (.tie 0 1 3) (.tie 0 1 4)) (.alt (.tie 0 1 6) (.cut 3 (.alt (.tie 0 3 3) (.alt (.tie 1 3 3) (.cut 2 (.alt (.tie 0 2 3) (.tie 1 2 3)) (.pack [(5,6,8)])))) (.pack [(1,2,6),(0,2,6)])))) (.pack [(1,3,5),(1,4,5)])) (.pack [(0,3,5),(0,4,5)]))
theorem a0065 : certify 1948705 t0065 = true := by decide +kernel
#print axioms a0065
def t0066 : Ticket := .pack [(3,6,7),(6,7,8),(5,6,7),(4,6,7),(5,7,8),(4,5,8)]
theorem a0066 : certify 1953072 t0066 = true := by decide +kernel
#print axioms a0066
def t0067 : Ticket := .pack [(0,2,3),(0,1,4),(1,5,6),(3,6,7)]
theorem a0067 : certify 1954032 t0067 = true := by decide +kernel
#print axioms a0067
def t0068 : Ticket := .pack [(1,3,6),(0,2,5),(4,7,8)]
theorem a0068 : certify 1954404 t0068 = true := by decide +kernel
#print axioms a0068
def t0069 : Ticket := .alt (.pack [(0,1,4),(3,6,8),(3,6,7),(2,5,8),(2,5,7),(1,6,8),(0,5,8),(2,3,8),(2,3,7),(1,6,7),(0,5,7),(1,2,8),(1,2,7),(0,3,8),(0,3,7)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 3) (.cut 0 (.tie 0 1 3) (.pack [(2,3,5)]))) (.pack [(2,3,6)])) (.pack [(1,6,8),(1,6,7),(0,5,8),(0,5,7)]))
theorem a0069 : certify 1954466 t0069 = true := by decide +kernel
#print axioms a0069
end Formal384b.Q13NineWord
