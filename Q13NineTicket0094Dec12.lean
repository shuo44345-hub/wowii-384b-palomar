module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0094 : Ticket := .pack [(3,4,5),(5,6,7),(2,4,7)]
theorem a0094 : certify 749368 t0094 = true := by decide +kernel
#print axioms a0094
def t0095 : Ticket := .pack [(0,4,5),(4,5,8)]
theorem a0095 : certify 784176 t0095 = true := by decide +kernel
#print axioms a0095
def t0096 : Ticket := .pack [(3,5,6),(4,7,8)]
theorem a0096 : certify 847544 t0096 = true := by decide +kernel
#print axioms a0096
def t0097 : Ticket := .pack [(0,1,2),(0,3,6),(2,5,6),(5,6,7)]
theorem a0097 : certify 876216 t0097 = true := by decide +kernel
#print axioms a0097
def t0098 : Ticket := .pack [(1,3,6),(0,2,5),(4,5,6)]
theorem a0098 : certify 906868 t0098 = true := by decide +kernel
#print axioms a0098
def t0099 : Ticket := .pack [(1,3,6),(0,2,5),(4,5,6)]
theorem a0099 : certify 908849 t0099 = true := by decide +kernel
#print axioms a0099
def t0100 : Ticket := .pack [(5,6,7),(4,5,6),(4,6,7),(3,4,5),(6,7,8),(5,6,8)]
theorem a0100 : certify 978736 t0100 = true := by decide +kernel
#print axioms a0100
def t0101 : Ticket := .pack [(0,1,2),(4,5,6),(4,7,8)]
theorem a0101 : certify 998832 t0101 = true := by decide +kernel
#print axioms a0101
end Formal384b.Q13NineWord
