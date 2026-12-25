module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0078 : Ticket := .pack [(6,7,8),(4,6,7),(2,5,6),(3,4,8)]
theorem a0078 : certify 2039344 t0078 = true := by decide +kernel
#print axioms a0078
def t0079 : Ticket := .pack [(5,6,7),(5,6,8),(2,6,7),(1,5,7),(3,4,8)]
theorem a0079 : certify 2043184 t0079 = true := by decide +kernel
#print axioms a0079
def t0080 : Ticket := .pack [(6,7,8)]
theorem a0080 : certify 2051376 t0080 = true := by decide +kernel
#print axioms a0080
def t0081 : Ticket := .alt (.pack [(0,1,5),(1,4,6),(1,6,7),(2,3,4)]) (.cut 8 (.cut 6 (.tie 6 8 8) (.pack [(1,4,7)])) (.pack [(0,1,5)]))
theorem a0081 : certify 2056424 t0081 = true := by decide +kernel
#print axioms a0081
def t0082 : Ticket := .pack [(6,7,8)]
theorem a0082 : certify 2057776 t0082 = true := by decide +kernel
#print axioms a0082
def t0083 : Ticket := .pack [(6,7,8),(1,3,6),(1,6,7),(1,5,6),(1,3,5),(1,6,8),(1,2,6)]
theorem a0083 : certify 2058529 t0083 = true := by decide +kernel
#print axioms a0083
def t0084 : Ticket := .pack [(0,2,4),(0,1,3),(6,7,8)]
theorem a0084 : certify 2066800 t0084 = true := by decide +kernel
#print axioms a0084
def t0085 : Ticket := .pack [(6,7,8),(4,6,7),(2,6,7),(2,5,6),(4,5,8),(2,6,8),(2,5,8)]
theorem a0085 : certify 2069616 t0085 = true := by decide +kernel
#print axioms a0085
end Formal384b.Q13NineWord
