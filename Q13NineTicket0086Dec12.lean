module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0086 : Ticket := .pack [(5,6,7),(2,6,7),(6,7,8),(2,4,6)]
theorem a0086 : certify 2073712 t0086 = true := by decide +kernel
#print axioms a0086
def t0087 : Ticket := .pack [(6,7,8),(2,6,7),(5,6,7),(2,6,8),(1,5,8),(1,5,7),(0,5,7)]
theorem a0087 : certify 2077729 t0087 = true := by decide +kernel
#print axioms a0087
def t0088 : Ticket := .pack [(6,7,8)]
theorem a0088 : certify 2081904 t0088 = true := by decide +kernel
#print axioms a0088
def t0089 : Ticket := .pack [(4,5,6),(3,7,8)]
theorem a0089 : certify 259896 t0089 = true := by decide +kernel
#print axioms a0089
def t0090 : Ticket := .pack [(3,5,6),(2,4,6),(3,5,8),(3,5,7),(5,6,8),(5,6,7)]
theorem a0090 : certify 454456 t0090 = true := by decide +kernel
#print axioms a0090
def t0091 : Ticket := .pack [(2,5,6),(0,4,6),(3,7,8)]
theorem a0091 : certify 515888 t0091 = true := by decide +kernel
#print axioms a0091
def t0092 : Ticket := .pack [(3,5,6),(5,6,7),(5,6,8),(3,7,8),(3,4,6)]
theorem a0092 : certify 522020 t0092 = true := by decide +kernel
#print axioms a0092
def t0093 : Ticket := .pack [(4,5,6),(3,7,8),(1,5,6),(0,4,6)]
theorem a0093 : certify 523568 t0093 = true := by decide +kernel
#print axioms a0093
end Formal384b.Q13NineWord
