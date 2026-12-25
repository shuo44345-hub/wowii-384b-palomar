module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0510 : Ticket := .pack [(6,7,8)]
theorem a0510 : certify 0 t0510 = true := by decide +kernel
#print axioms a0510
def t0511 : Ticket := .pack [(6,7,8)]
theorem a0511 : certify 32 t0511 = true := by decide +kernel
#print axioms a0511
def t0512 : Ticket := .pack [(6,7,8)]
theorem a0512 : certify 1056 t0512 = true := by decide +kernel
#print axioms a0512
def t0513 : Ticket := .pack [(6,7,8)]
theorem a0513 : certify 17440 t0513 = true := by decide +kernel
#print axioms a0513
def t0514 : Ticket := .pack [(6,7,8)]
theorem a0514 : certify 148512 t0514 = true := by decide +kernel
#print axioms a0514
def t0515 : Ticket := .pack [(6,7,8)]
theorem a0515 : certify 672800 t0515 = true := by decide +kernel
#print axioms a0515
def t0516 : Ticket := .pack [(6,7,8)]
theorem a0516 : certify 1721376 t0516 = true := by decide +kernel
#print axioms a0516
def t0517 : Ticket := .pack [(6,7,8)]
theorem a0517 : certify 1057 t0517 = true := by decide +kernel
#print axioms a0517
end Formal384b.Q13NineWord
