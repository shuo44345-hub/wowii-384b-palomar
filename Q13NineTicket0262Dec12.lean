module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0262 : Ticket := .pack [(6,7,8)]
theorem a0262 : certify 2092336 t0262 = true := by decide +kernel
#print axioms a0262
def t0263 : Ticket := .pack [(1,5,6)]
theorem a0263 : certify 2093488 t0263 = true := by decide +kernel
#print axioms a0263
def t0264 : Ticket := .pack [(6,7,8)]
theorem a0264 : certify 2094384 t0264 = true := by decide +kernel
#print axioms a0264
def t0265 : Ticket := .pack [(6,7,8)]
theorem a0265 : certify 2094640 t0265 = true := by decide +kernel
#print axioms a0265
def t0266 : Ticket := .pack [(1,4,6),(6,7,8)]
theorem a0266 : certify 2095649 t0266 = true := by decide +kernel
#print axioms a0266
def t0267 : Ticket := .pack [(6,7,8)]
theorem a0267 : certify 2096161 t0267 = true := by decide +kernel
#print axioms a0267
end Formal384b.Q13NineWord
