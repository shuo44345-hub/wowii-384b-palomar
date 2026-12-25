module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0254 : Ticket := .pack [(2,4,6),(5,6,7)]
theorem a0254 : certify 2076450 t0254 = true := by decide +kernel
#print axioms a0254
def t0255 : Ticket := .pack [(4,5,6)]
theorem a0255 : certify 2080048 t0255 = true := by decide +kernel
#print axioms a0255
def t0256 : Ticket := .pack [(1,2,6),(5,6,7)]
theorem a0256 : certify 2080289 t0256 = true := by decide +kernel
#print axioms a0256
def t0257 : Ticket := .pack [(6,7,8)]
theorem a0257 : certify 2084208 t0257 = true := by decide +kernel
#print axioms a0257
def t0258 : Ticket := .pack [(6,7,8)]
theorem a0258 : certify 2084642 t0258 = true := by decide +kernel
#print axioms a0258
def t0259 : Ticket := .pack [(6,7,8)]
theorem a0259 : certify 2088496 t0259 = true := by decide +kernel
#print axioms a0259
def t0260 : Ticket := .pack [(0,2,6),(4,6,7)]
theorem a0260 : certify 2090572 t0260 = true := by decide +kernel
#print axioms a0260
def t0261 : Ticket := .pack [(1,2,4),(6,7,8)]
theorem a0261 : certify 2090634 t0261 = true := by decide +kernel
#print axioms a0261
end Formal384b.Q13NineWord
