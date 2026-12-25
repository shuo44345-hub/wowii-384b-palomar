module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0054 : Ticket := .pack [(1,4,6),(4,5,7),(1,6,7),(3,4,7),(0,5,7),(4,5,8),(4,7,8)]
theorem a0054 : certify 1798824 t0054 = true := by decide +kernel
#print axioms a0054
def t0055 : Ticket := .pack [(0,4,5),(6,7,8),(5,6,7)]
theorem a0055 : certify 1798948 t0055 = true := by decide +kernel
#print axioms a0055
def t0056 : Ticket := .pack [(6,7,8),(4,5,6),(2,6,7)]
theorem a0056 : certify 1815856 t0056 = true := by decide +kernel
#print axioms a0056
def t0057 : Ticket := .pack [(6,7,8)]
theorem a0057 : certify 1824304 t0057 = true := by decide +kernel
#print axioms a0057
def t0058 : Ticket := .alt (.pack [(0,4,5),(6,7,8),(5,6,7),(4,7,8)]) (.cut 8 (.cut 7 (.tie 7 8 8) (.pack [(1,4,6)])) (.pack [(0,4,5)]))
theorem a0058 : certify 1831457 t0058 = true := by decide +kernel
#print axioms a0058
def t0059 : Ticket := .pack [(6,7,8)]
theorem a0059 : certify 1831969 t0059 = true := by decide +kernel
#print axioms a0059
def t0060 : Ticket := .alt (.pack [(3,5,6),(2,6,7),(2,6,8),(4,7,8),(3,6,7),(3,5,7),(6,7,8),(3,6,8),(3,5,8),(4,6,7),(0,3,5),(2,3,6)]) (.cut 8 (.cut 7 (.cut 6 (.tie 6 7 2) (.pack [(4,7,8)])) (.pack [(3,5,6)])) (.pack [(4,6,7),(2,6,7)]))
theorem a0060 : certify 1883312 t0060 = true := by decide +kernel
#print axioms a0060
def t0061 : Ticket := .alt (.pack [(3,6,8),(1,5,8),(4,6,7),(3,5,7),(3,5,8),(3,6,7),(1,6,7),(4,7,8),(6,7,8),(1,6,8),(1,5,7),(4,6,8),(0,3,8),(5,7,8),(4,5,8),(4,5,7),(0,3,7),(3,7,8),(2,4,7)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 3) (.alt (.tie 1 2 4) (.cut 0 (.alt (.tie 0 1 3) (.cut 4 (.alt (.tie 0 4 2) (.cut 3 (.alt (.tie 0 3 3) (.tie 3 4 5)) (.pack [(1,5,6)]))) (.pack [(0,1,2),(0,3,8),(0,3,7)]))) (.pack [(1,2,6),(3,7,8)])))) (.pack [(3,5,6),(0,3,6)])) (.pack [(0,3,4),(0,4,8),(0,4,7)]))
theorem a0061 : certify 1894832 t0061 = true := by decide +kernel
#print axioms a0061
end Formal384b.Q13NineWord
