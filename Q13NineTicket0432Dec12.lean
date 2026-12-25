module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0432 : Ticket := .pack [(6,7,8)]
theorem a0432 : certify 2096688 t0432 = true := by decide +kernel
#print axioms a0432
def t0433 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0433 : certify 1011580 t0433 = true := by decide +kernel
#print axioms a0433
def t0434 : Ticket := .pack [(5,6,7)]
theorem a0434 : certify 1015736 t0434 = true := by decide +kernel
#print axioms a0434
def t0435 : Ticket := .pack [(5,6,7)]
theorem a0435 : certify 1046388 t0435 = true := by decide +kernel
#print axioms a0435
def t0436 : Ticket := .pack [(5,6,7)]
theorem a0436 : certify 1048248 t0436 = true := by decide +kernel
#print axioms a0436
def t0437 : Ticket := .pack [(5,6,7)]
theorem a0437 : certify 1048496 t0437 = true := by decide +kernel
#print axioms a0437
def t0438 : Ticket := .pack [(3,4,6),(4,6,8)]
theorem a0438 : certify 1308540 t0438 = true := by decide +kernel
#print axioms a0438
def t0439 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0439 : certify 1474492 t0439 = true := by decide +kernel
#print axioms a0439
end Formal384b.Q13NineWord
