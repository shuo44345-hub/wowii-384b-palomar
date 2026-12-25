module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0118 : Ticket := .pack [(1,5,6),(0,4,5),(5,6,8),(5,6,7)]
theorem a0118 : certify 1047073 t0118 = true := by decide +kernel
#print axioms a0118
def t0119 : Ticket := .pack [(3,4,5),(4,6,7),(3,5,7),(3,5,8)]
theorem a0119 : certify 1240888 t0119 = true := by decide +kernel
#print axioms a0119
def t0120 : Ticket := .pack [(0,4,6),(4,6,8)]
theorem a0120 : certify 1308464 t0120 = true := by decide +kernel
#print axioms a0120
def t0121 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0121 : certify 1466040 t0121 = true := by decide +kernel
#print axioms a0121
def t0122 : Ticket := .pack [(2,3,5),(0,1,4)]
theorem a0122 : certify 1496692 t0122 = true := by decide +kernel
#print axioms a0122
def t0123 : Ticket := .pack [(1,4,6),(3,5,6),(3,5,8),(3,5,7)]
theorem a0123 : certify 1498673 t0123 = true := by decide +kernel
#print axioms a0123
def t0124 : Ticket := .pack [(5,6,7),(4,6,7),(6,7,8),(3,4,6)]
theorem a0124 : certify 1503024 t0124 = true := by decide +kernel
#print axioms a0124
def t0125 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0125 : certify 1535784 t0125 = true := by decide +kernel
#print axioms a0125
end Formal384b.Q13NineWord
