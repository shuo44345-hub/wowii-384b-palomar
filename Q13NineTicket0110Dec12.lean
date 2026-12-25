module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0110 : Ticket := .pack [(0,1,3),(2,4,6),(5,6,8),(2,6,8),(2,6,7),(2,4,8),(2,4,7)]
theorem a0110 : certify 1027688 t0110 = true := by decide +kernel
#print axioms a0110
def t0111 : Ticket := .pack [(1,2,6),(0,5,6),(0,1,3)]
theorem a0111 : certify 1027874 t0111 = true := by decide +kernel
#print axioms a0111
def t0112 : Ticket := .pack [(1,2,6),(0,4,5),(0,3,5),(0,5,8),(0,5,7)]
theorem a0112 : certify 1031713 t0112 = true := by decide +kernel
#print axioms a0112
def t0113 : Ticket := .pack [(5,6,7),(4,5,6),(3,6,7),(6,7,8),(3,4,8)]
theorem a0113 : certify 1039920 t0113 = true := by decide +kernel
#print axioms a0113
def t0114 : Ticket := .alt (.pack [(0,5,6),(2,4,8),(2,4,7),(1,3,8),(1,3,7),(4,7,8),(2,3,8),(2,3,7),(1,4,8),(1,4,7)]) (.cut 6 (.cut 2 (.alt (.tie 2 6 4) (.cut 5 (.tie 2 5 4) (.pack [(0,2,6)]))) (.pack [(1,3,4)])) (.pack [(0,2,5),(0,5,8),(0,5,7)]))
theorem a0114 : certify 1041996 t0114 = true := by decide +kernel
#print axioms a0114
def t0115 : Ticket := .pack [(1,2,4),(0,5,6),(3,7,8)]
theorem a0115 : certify 1042058 t0115 = true := by decide +kernel
#print axioms a0115
def t0116 : Ticket := .pack [(5,6,7),(4,5,6),(5,6,8),(3,4,8),(1,5,6)]
theorem a0116 : certify 1043760 t0116 = true := by decide +kernel
#print axioms a0116
def t0117 : Ticket := .pack [(5,6,7),(3,4,8),(4,7,8)]
theorem a0117 : certify 1046064 t0117 = true := by decide +kernel
#print axioms a0117
end Formal384b.Q13NineWord
