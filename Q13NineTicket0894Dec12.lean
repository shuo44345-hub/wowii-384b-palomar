module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0894 : Ticket := .pack [(0,6,7),(3,4,6)]
theorem a0894 : certify 1199343 t0894 = true := by decide +kernel
#print axioms a0894
end Formal384b.Q13NineWord
