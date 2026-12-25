module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0134 : Ticket := .pack [(3,4,5),(6,7,8),(5,6,7),(3,6,7)]
theorem a0134 : certify 1767188 t0134 = true := by decide +kernel
#print axioms a0134
def t0135 : Ticket := .pack [(6,7,8)]
theorem a0135 : certify 1797928 t0135 = true := by decide +kernel
#print axioms a0135
def t0136 : Ticket := .pack [(6,7,8)]
theorem a0136 : certify 1799972 t0136 = true := by decide +kernel
#print axioms a0136
def t0137 : Ticket := .pack [(4,5,6),(2,6,7),(6,7,8),(4,5,7)]
theorem a0137 : certify 1817904 t0137 = true := by decide +kernel
#print axioms a0137
def t0138 : Ticket := .pack [(4,5,6),(4,5,7),(6,7,8),(1,6,7)]
theorem a0138 : certify 1825584 t0138 = true := by decide +kernel
#print axioms a0138
def t0139 : Ticket := .pack [(1,5,6),(4,5,8),(4,5,7),(1,6,7),(3,6,7),(0,4,7)]
theorem a0139 : certify 1831344 t0139 = true := by decide +kernel
#print axioms a0139
def t0140 : Ticket := .pack [(0,4,5),(6,7,8),(1,6,7)]
theorem a0140 : certify 1831716 t0140 = true := by decide +kernel
#print axioms a0140
def t0141 : Ticket := .pack [(6,7,8)]
theorem a0141 : certify 1832240 t0141 = true := by decide +kernel
#print axioms a0141
end Formal384b.Q13NineWord
