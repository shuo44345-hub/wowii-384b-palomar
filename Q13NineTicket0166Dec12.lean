module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0166 : Ticket := .pack [(0,2,6),(4,6,7)]
theorem a0166 : certify 2057804 t0166 = true := by decide +kernel
#print axioms a0166
def t0167 : Ticket := .pack [(5,6,7),(4,5,6),(3,4,8)]
theorem a0167 : certify 2059048 t0167 = true := by decide +kernel
#print axioms a0167
def t0168 : Ticket := .pack [(6,7,8)]
theorem a0168 : certify 2059568 t0168 = true := by decide +kernel
#print axioms a0168
def t0169 : Ticket := .pack [(4,6,7),(1,5,6),(6,7,8)]
theorem a0169 : certify 2060720 t0169 = true := by decide +kernel
#print axioms a0169
def t0170 : Ticket := .pack [(1,4,6),(5,6,7)]
theorem a0170 : certify 2060968 t0170 = true := by decide +kernel
#print axioms a0170
def t0171 : Ticket := .pack [(1,2,6),(0,1,3),(5,7,8)]
theorem a0171 : certify 2067298 t0171 = true := by decide +kernel
#print axioms a0171
def t0172 : Ticket := .pack [(2,5,6),(4,6,7),(2,6,7),(6,7,8),(4,5,8),(2,6,8),(2,5,8)]
theorem a0172 : certify 2071664 t0172 = true := by decide +kernel
#print axioms a0172
def t0173 : Ticket := .pack [(1,2,6),(0,4,6),(0,3,5)]
theorem a0173 : certify 2072067 t0173 = true := by decide +kernel
#print axioms a0173
end Formal384b.Q13NineWord
