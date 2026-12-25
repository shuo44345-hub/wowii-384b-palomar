module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0214 : Ticket := .pack [(6,7,8)]
theorem a0214 : certify 1765176 t0214 = true := by decide +kernel
#print axioms a0214
def t0215 : Ticket := .pack [(0,1,2),(4,5,7),(4,5,6)]
theorem a0215 : certify 1768368 t0215 = true := by decide +kernel
#print axioms a0215
def t0216 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0216 : certify 1769112 t0216 = true := by decide +kernel
#print axioms a0216
def t0217 : Ticket := .pack [(6,7,8)]
theorem a0217 : certify 1797944 t0217 = true := by decide +kernel
#print axioms a0217
def t0218 : Ticket := .pack [(2,4,5),(0,1,3)]
theorem a0218 : certify 1810040 t0218 = true := by decide +kernel
#print axioms a0218
def t0219 : Ticket := .pack [(1,4,5),(0,2,3)]
theorem a0219 : certify 1815800 t0219 = true := by decide +kernel
#print axioms a0219
def t0220 : Ticket := .pack [(1,3,5),(0,2,4)]
theorem a0220 : certify 1815924 t0220 = true := by decide +kernel
#print axioms a0220
def t0221 : Ticket := .pack [(1,4,5),(0,3,4)]
theorem a0221 : certify 1817905 t0221 = true := by decide +kernel
#print axioms a0221
end Formal384b.Q13NineWord
