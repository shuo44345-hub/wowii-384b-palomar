module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0198 : Ticket := .pack [(1,5,6),(1,3,4),(0,3,5)]
theorem a0198 : certify 1014441 t0198 = true := by decide +kernel
#print axioms a0198
def t0199 : Ticket := .pack [(0,3,4),(1,5,8)]
theorem a0199 : certify 1015216 t0199 = true := by decide +kernel
#print axioms a0199
def t0200 : Ticket := .pack [(0,3,5),(0,1,2)]
theorem a0200 : certify 1015464 t0200 = true := by decide +kernel
#print axioms a0200
def t0201 : Ticket := .pack [(2,4,5),(0,1,3)]
theorem a0201 : certify 1035896 t0201 = true := by decide +kernel
#print axioms a0201
def t0202 : Ticket := .pack [(1,2,5),(5,6,7),(4,6,7)]
theorem a0202 : certify 1039921 t0202 = true := by decide +kernel
#print axioms a0202
def t0203 : Ticket := .pack [(5,6,7),(3,4,8),(4,7,8)]
theorem a0203 : certify 1044272 t0203 = true := by decide +kernel
#print axioms a0203
def t0204 : Ticket := .pack [(5,6,7)]
theorem a0204 : certify 1046320 t0204 = true := by decide +kernel
#print axioms a0204
def t0205 : Ticket := .pack [(0,4,5),(5,6,7),(5,6,8)]
theorem a0205 : certify 1048097 t0205 = true := by decide +kernel
#print axioms a0205
end Formal384b.Q13NineWord
