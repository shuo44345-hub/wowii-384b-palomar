module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t1042 : Ticket := .pack [(4,6,7)]
theorem a1042 : certify 1236463 t1042 = true := by decide +kernel
#print axioms a1042
def t1043 : Ticket := .pack [(6,7,8)]
theorem a1043 : certify 1760751 t1043 = true := by decide +kernel
#print axioms a1043
end Formal384b.Q13NineWord
