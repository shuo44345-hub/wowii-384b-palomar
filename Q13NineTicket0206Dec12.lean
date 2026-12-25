module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0206 : Ticket := .pack [(5,6,7),(3,4,8),(4,7,8)]
theorem a0206 : certify 1048112 t0206 = true := by decide +kernel
#print axioms a0206
def t0207 : Ticket := .pack [(3,4,6),(4,6,8)]
theorem a0207 : certify 1308472 t0207 = true := by decide +kernel
#print axioms a0207
def t0208 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0208 : certify 1503032 t0208 = true := by decide +kernel
#print axioms a0208
def t0209 : Ticket := .pack [(0,4,6),(5,6,7)]
theorem a0209 : certify 1564464 t0209 = true := by decide +kernel
#print axioms a0209
def t0210 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0210 : certify 1568552 t0210 = true := by decide +kernel
#print axioms a0210
def t0211 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0211 : certify 1570596 t0211 = true := by decide +kernel
#print axioms a0211
def t0212 : Ticket := .pack [(0,4,6),(5,6,7)]
theorem a0212 : certify 1572144 t0212 = true := by decide +kernel
#print axioms a0212
def t0213 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0213 : certify 1752760 t0213 = true := by decide +kernel
#print axioms a0213
end Formal384b.Q13NineWord
