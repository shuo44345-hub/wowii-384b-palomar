module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0190 : Ticket := .pack [(4,5,6),(2,3,6),(1,3,5)]
theorem a0190 : certify 521588 t0190 = true := by decide +kernel
#print axioms a0190
def t0191 : Ticket := .pack [(3,5,6),(0,2,5),(0,1,4)]
theorem a0191 : certify 522084 t0191 = true := by decide +kernel
#print axioms a0191
def t0192 : Ticket := .pack [(4,5,6),(1,3,5),(0,3,4)]
theorem a0192 : certify 523569 t0192 = true := by decide +kernel
#print axioms a0192
def t0193 : Ticket := .pack [(3,4,5),(4,5,8)]
theorem a0193 : certify 782136 t0193 = true := by decide +kernel
#print axioms a0193
def t0194 : Ticket := .pack [(0,4,5),(4,5,8)]
theorem a0194 : certify 786224 t0194 = true := by decide +kernel
#print axioms a0194
def t0195 : Ticket := .pack [(3,4,5),(3,4,8)]
theorem a0195 : certify 1007288 t0195 = true := by decide +kernel
#print axioms a0195
def t0196 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0196 : certify 1011512 t0196 = true := by decide +kernel
#print axioms a0196
def t0197 : Ticket := .pack [(1,5,6),(0,3,4),(2,7,8)]
theorem a0197 : certify 1014193 t0197 = true := by decide +kernel
#print axioms a0197
end Formal384b.Q13NineWord
