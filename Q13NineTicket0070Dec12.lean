module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0070 : Ticket := .pack [(5,6,7),(4,5,6),(4,6,7),(6,7,8)]
theorem a0070 : certify 1955376 t0070 = true := by decide +kernel
#print axioms a0070
def t0071 : Ticket := .pack [(1,3,6),(0,2,5),(4,7,8)]
theorem a0071 : certify 1956385 t0071 = true := by decide +kernel
#print axioms a0071
def t0072 : Ticket := .alt (.pack [(0,2,3),(1,5,6),(5,7,8),(3,6,7),(3,6,8)]) (.cut 8 (.cut 7 (.tie 7 8 4) (.pack [(1,5,6)])) (.pack [(3,6,7)]))
theorem a0072 : certify 1962145 t0072 = true := by decide +kernel
#print axioms a0072
def t0073 : Ticket := .pack [(2,5,6),(3,5,7),(2,6,7),(4,6,7),(3,5,8),(2,6,8),(2,5,8)]
theorem a0073 : certify 2006576 t0073 = true := by decide +kernel
#print axioms a0073
def t0074 : Ticket := .alt (.pack [(6,7,8),(5,6,7),(2,6,7),(2,6,8),(4,5,8)]) (.cut 3 (.cut 0 (.alt (.tie 0 3 5) (.cut 2 (.alt (.tie 0 2 2) (.cut 7 (.tie 3 7 5) (.pack [(2,6,8)]))) (.pack [(6,7,8)]))) (.pack [(1,3,5)])) (.pack [(1,5,7)]))
theorem a0074 : certify 2010416 t0074 = true := by decide +kernel
#print axioms a0074
def t0075 : Ticket := .pack [(6,7,8),(2,6,7),(4,6,7),(2,6,8),(5,6,7),(1,5,7),(3,5,8)]
theorem a0075 : certify 2012336 t0075 = true := by decide +kernel
#print axioms a0075
def t0076 : Ticket := .pack [(6,7,8)]
theorem a0076 : certify 2020912 t0076 = true := by decide +kernel
#print axioms a0076
def t0077 : Ticket := .pack [(6,7,8)]
theorem a0077 : certify 2025008 t0077 = true := by decide +kernel
#print axioms a0077
end Formal384b.Q13NineWord
