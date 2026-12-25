module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0825 : Ticket := .alt (.pack [(3,6,8),(2,4,8),(0,1,8),(2,6,7),(2,6,8),(3,6,7),(1,4,7),(1,4,8),(0,1,7),(6,7,8),(1,7,8),(3,4,8),(3,4,7),(2,4,7)]) (.cut 4 (.cut 0 (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.cut 7 (.alt (.tie 0 7 3) (.tie 4 7 3)) (.pack [(3,4,8),(0,3,8)])))) (.alt (.pack [(1,4,7),(1,4,8),(1,7,8),(1,3,4),(1,2,4)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 4 7 3)) (.alt (.pack [(1,4,8),(3,6,8),(2,6,8)]) (.cut 8 (.tie 4 8 3) (.pack [(1,4,7)])))))) (.alt (.pack [(0,1,7),(0,1,8),(1,7,8),(0,1,3),(0,1,2)]) (.cut 0 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 0 7 3)) (.alt (.pack [(0,1,8),(3,6,8),(2,6,8)]) (.cut 8 (.tie 0 8 3) (.pack [(0,1,7)])))) (.pack [(1,7,8)]))))
theorem a0825 : certify 527592 t0825 = true := by decide +kernel
#print axioms a0825
def t0826 : Ticket := .alt (.pack [(3,6,8),(3,6,7),(2,4,8),(0,1,8),(6,7,8),(2,4,7),(0,1,7),(3,4,6),(2,6,8),(2,6,7),(1,4,7),(2,7,8),(1,4,8),(0,2,8),(0,2,7)]) (.cut 7 (.cut 3 (.alt (.tie 3 7 3) (.cut 8 (.tie 7 8 2) (.pack [(3,6,7)]))) (.alt (.pack [(6,7,8)]) (.cut 8 (.tie 7 8 2) (.pack [(3,6,7)])))) (.pack [(3,6,8)]))
theorem a0826 : certify 543976 t0826 = true := by decide +kernel
#print axioms a0826
def t0827 : Ticket := .alt (.pack [(6,7,8),(3,6,7),(2,6,7)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(3,6,8),(3,4,8)])) (.pack [(3,6,7),(3,4,7)]))
theorem a0827 : certify 675048 t0827 = true := by decide +kernel
#print axioms a0827
def t0828 : Ticket := .pack [(3,7,8)]
theorem a0828 : certify 1050824 t0828 = true := by decide +kernel
#print axioms a0828
end Formal384b.Q13NineWord
