module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0392 : Ticket := .pack [(1,4,6),(5,6,7)]
theorem a0392 : certify 1572145 t0392 = true := by decide +kernel
#print axioms a0392
def t0393 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0393 : certify 1736604 t0393 = true := by decide +kernel
#print axioms a0393
def t0394 : Ticket := .pack [(3,4,5),(0,2,4)]
theorem a0394 : certify 1765212 t0394 = true := by decide +kernel
#print axioms a0394
def t0395 : Ticket := .pack [(6,7,8)]
theorem a0395 : certify 1769144 t0395 = true := by decide +kernel
#print axioms a0395
def t0396 : Ticket := .pack [(6,7,8)]
theorem a0396 : certify 1769392 t0396 = true := by decide +kernel
#print axioms a0396
def t0397 : Ticket := .pack [(6,7,8)]
theorem a0397 : certify 1830712 t0397 = true := by decide +kernel
#print axioms a0397
def t0398 : Ticket := .pack [(6,7,8)]
theorem a0398 : certify 1832184 t0398 = true := by decide +kernel
#print axioms a0398
def t0399 : Ticket := .pack [(6,7,8)]
theorem a0399 : certify 1832308 t0399 = true := by decide +kernel
#print axioms a0399
end Formal384b.Q13NineWord
