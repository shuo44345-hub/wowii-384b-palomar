module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0222 : Ticket := .pack [(6,7,8)]
theorem a0222 : certify 1826608 t0222 = true := by decide +kernel
#print axioms a0222
def t0223 : Ticket := .pack [(0,2,3),(4,5,7),(1,6,7),(6,7,8)]
theorem a0223 : certify 1831408 t0223 = true := by decide +kernel
#print axioms a0223
def t0224 : Ticket := .pack [(1,4,5),(0,2,3)]
theorem a0224 : certify 1832152 t0224 = true := by decide +kernel
#print axioms a0224
def t0225 : Ticket := .pack [(1,3,5),(0,2,4)]
theorem a0225 : certify 1832276 t0225 = true := by decide +kernel
#print axioms a0225
def t0226 : Ticket := .pack [(6,7,8)]
theorem a0226 : certify 1832740 t0226 = true := by decide +kernel
#print axioms a0226
def t0227 : Ticket := .pack [(6,7,8)]
theorem a0227 : certify 1832752 t0227 = true := by decide +kernel
#print axioms a0227
def t0228 : Ticket := .pack [(0,4,5),(1,3,8)]
theorem a0228 : certify 1833761 t0228 = true := by decide +kernel
#print axioms a0228
def t0229 : Ticket := .pack [(1,4,5),(0,3,4)]
theorem a0229 : certify 1834257 t0229 = true := by decide +kernel
#print axioms a0229
end Formal384b.Q13NineWord
