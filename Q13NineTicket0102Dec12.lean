module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0102 : Ticket := .pack [(0,1,2),(4,5,6),(0,3,5)]
theorem a0102 : certify 999080 t0102 = true := by decide +kernel
#print axioms a0102
def t0103 : Ticket := .pack [(5,6,7),(3,4,6),(3,4,7),(3,4,8)]
theorem a0103 : certify 1011496 t0103 = true := by decide +kernel
#print axioms a0103
def t0104 : Ticket := .pack [(5,6,7),(3,4,8),(4,7,8)]
theorem a0104 : certify 1011504 t0104 = true := by decide +kernel
#print axioms a0104
def t0105 : Ticket := .pack [(0,4,5),(5,6,7),(5,6,8)]
theorem a0105 : certify 1013540 t0105 = true := by decide +kernel
#print axioms a0105
def t0106 : Ticket := .pack [(1,5,6),(0,3,4),(2,7,8)]
theorem a0106 : certify 1014192 t0106 = true := by decide +kernel
#print axioms a0106
def t0107 : Ticket := .pack [(1,4,6),(0,3,5),(0,1,2)]
theorem a0107 : certify 1014440 t0107 = true := by decide +kernel
#print axioms a0107
def t0108 : Ticket := .pack [(2,5,6),(4,7,8)]
theorem a0108 : certify 1023600 t0108 = true := by decide +kernel
#print axioms a0108
def t0109 : Ticket := .pack [(0,2,4),(2,5,6),(3,7,8)]
theorem a0109 : certify 1027440 t0109 = true := by decide +kernel
#print axioms a0109
end Formal384b.Q13NineWord
