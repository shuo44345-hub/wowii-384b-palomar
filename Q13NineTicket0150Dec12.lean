module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0150 : Ticket := .pack [(1,3,6),(4,6,7),(3,6,7),(6,7,8),(4,5,8),(3,6,8)]
theorem a0150 : certify 1896228 t0150 = true := by decide +kernel
#print axioms a0150
def t0151 : Ticket := .pack [(0,2,4),(0,1,3)]
theorem a0151 : certify 1953136 t0151 = true := by decide +kernel
#print axioms a0151
def t0152 : Ticket := .pack [(0,1,3),(3,6,7),(2,5,6)]
theorem a0152 : certify 1953570 t0152 = true := by decide +kernel
#print axioms a0152
def t0153 : Ticket := .pack [(0,2,5),(0,1,4)]
theorem a0153 : certify 1955428 t0153 = true := by decide +kernel
#print axioms a0153
def t0154 : Ticket := .pack [(0,1,4),(3,6,7),(6,7,8)]
theorem a0154 : certify 1955490 t0154 = true := by decide +kernel
#print axioms a0154
def t0155 : Ticket := .pack [(3,6,7),(5,6,7),(6,7,8)]
theorem a0155 : certify 1957424 t0155 = true := by decide +kernel
#print axioms a0155
def t0156 : Ticket := .pack [(3,6,7),(4,5,6),(4,5,7)]
theorem a0156 : certify 1961264 t0156 = true := by decide +kernel
#print axioms a0156
def t0157 : Ticket := .pack [(5,6,7),(3,6,7),(6,7,8)]
theorem a0157 : certify 1963184 t0157 = true := by decide +kernel
#print axioms a0157
end Formal384b.Q13NineWord
