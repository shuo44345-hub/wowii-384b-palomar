module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0126 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0126 : certify 1537828 t0126 = true := by decide +kernel
#print axioms a0126
def t0127 : Ticket := .pack [(0,4,6),(5,6,7)]
theorem a0127 : certify 1570096 t0127 = true := by decide +kernel
#print axioms a0127
def t0128 : Ticket := .pack [(4,5,6),(3,6,7),(6,7,8),(4,5,7)]
theorem a0128 : certify 1695536 t0128 = true := by decide +kernel
#print axioms a0128
def t0129 : Ticket := .pack [(0,4,5),(3,6,8),(6,7,8)]
theorem a0129 : certify 1701668 t0129 = true := by decide +kernel
#print axioms a0129
def t0130 : Ticket := .pack [(6,7,8)]
theorem a0130 : certify 1728184 t0130 = true := by decide +kernel
#print axioms a0130
def t0131 : Ticket := .pack [(6,7,8)]
theorem a0131 : certify 1760817 t0131 = true := by decide +kernel
#print axioms a0131
def t0132 : Ticket := .pack [(3,4,5),(6,7,8),(4,6,7),(5,6,7)]
theorem a0132 : certify 1765144 t0132 = true := by decide +kernel
#print axioms a0132
def t0133 : Ticket := .pack [(6,7,8)]
theorem a0133 : certify 1765168 t0133 = true := by decide +kernel
#print axioms a0133
end Formal384b.Q13NineWord
