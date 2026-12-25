module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0820 : Ticket := .alt (.pack [(0,7,8),(3,7,8),(2,7,8),(1,7,8),(2,3,6),(3,6,7),(2,6,7),(1,6,7),(0,1,7),(3,6,8),(2,6,8),(1,6,8),(0,1,8)]) (.cut 3 (.cut 2 (.alt (.alt (.tie 2 3 3) (.tie 2 3 4)) (.alt (.tie 2 3 5) (.cut 1 (.alt (.alt (.tie 1 2 3) (.alt (.tie 1 2 4) (.tie 1 2 5))) (.alt (.tie 1 3 3) (.alt (.tie 1 3 4) (.tie 1 3 5)))) (.alt (.pack [(3,6,8),(2,6,8),(3,7,8),(2,7,8)]) (.cut 0 (.alt (.tie 0 2 3) (.tie 0 3 3)) (.pack [(3,7,8),(2,7,8)])))))) (.alt (.pack [(3,6,8),(1,6,8),(3,7,8),(1,7,8),(3,6,7),(1,6,7)]) (.cut 1 (.alt (.tie 1 3 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 3 3)) (.pack [(3,7,8),(1,7,8)]))) (.alt (.pack [(3,6,8),(3,7,8),(3,6,7),(3,5,6),(3,4,6)]) (.cut 8 (.tie 3 8 3) (.pack [(3,6,7)])))))) (.alt (.pack [(2,6,8),(1,6,8),(2,7,8),(1,7,8),(2,6,7),(1,6,7)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 3) (.cut 0 (.alt (.tie 0 1 3) (.tie 0 2 3)) (.pack [(2,7,8),(1,7,8)]))) (.alt (.pack [(2,6,8),(3,6,8),(2,7,8),(2,5,6),(2,4,6)]) (.cut 8 (.tie 2 8 3) (.pack [(2,6,7)])))) (.alt (.pack [(1,6,8),(3,6,8),(1,7,8),(1,5,6),(1,4,6)]) (.cut 8 (.cut 1 (.tie 1 8 3) (.pack [(3,6,7)])) (.pack [(1,6,7)]))))))
theorem a0820 : certify 1575143 t0820 = true := by decide +kernel
#print axioms a0820
def t0821 : Ticket := .alt (.pack [(1,7,8),(3,6,7),(2,6,7),(3,6,8),(2,7,8),(3,7,8),(2,6,8),(0,1,8)]) (.cut 3 (.cut 2 (.tie 2 3 3) (.pack [(3,7,8)])) (.pack [(2,7,8)]))
theorem a0821 : certify 1576167 t0821 = true := by decide +kernel
#print axioms a0821
def t0822 : Ticket := .pack [(3,6,7),(1,2,8),(3,5,6)]
theorem a0822 : certify 1592551 t0822 = true := by decide +kernel
#print axioms a0822
def t0823 : Ticket := .pack [(6,7,8)]
theorem a0823 : certify 1723623 t0823 = true := by decide +kernel
#print axioms a0823
def t0824 : Ticket := .alt (.pack [(3,6,8),(2,4,8),(0,1,8),(3,4,7),(1,6,7),(0,2,7),(2,6,8),(1,4,8),(0,3,8),(3,4,8),(1,6,8),(0,2,8),(6,7,8),(3,7,8),(3,6,7),(2,6,7),(2,4,7),(1,4,7),(0,3,7),(0,1,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 6 2)) (.alt (.tie 4 6 3) (.alt (.tie 4 6 4) (.cut 0 (.alt (.alt (.tie 0 4 3) (.tie 0 4 4)) (.alt (.tie 0 6 3) (.tie 0 6 4))) (.alt (.pack [(3,6,7),(3,4,7),(3,6,8),(3,4,8)]) (.cut 7 (.alt (.tie 4 7 3) (.alt (.tie 6 7 3) (.cut 8 (.alt (.tie 4 8 3) (.tie 6 8 3)) (.pack [(3,6,7),(3,4,7)])))) (.alt (.pack [(3,6,8),(3,4,8)]) (.cut 8 (.alt (.tie 4 8 3) (.tie 6 8 3)) (.pack [(3,6,7),(3,4,7)]))))))))) (.alt (.pack [(3,6,8),(3,6,7),(0,3,7),(0,3,8),(3,7,8),(2,6,7),(1,6,7),(0,2,7),(0,1,7),(2,6,8),(1,6,8),(0,2,8),(0,1,8)]) (.cut 0 (.alt (.tie 0 6 2) (.alt (.tie 0 6 3) (.cut 7 (.alt (.tie 0 7 3) (.alt (.tie 6 7 3) (.cut 8 (.alt (.tie 0 8 3) (.tie 6 8 3)) (.pack [(3,6,7),(0,3,7)])))) (.alt (.pack [(3,6,8),(0,3,8)]) (.cut 8 (.alt (.tie 0 8 3) (.tie 6 8 3)) (.pack [(3,6,7),(0,3,7)])))))) (.alt (.pack [(2,3,6),(1,6,7),(1,6,8),(3,7,8),(3,6,7),(2,6,7),(3,6,8),(2,6,8)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 6 7 3) (.cut 8 (.tie 6 8 3) (.pack [(3,6,7)])))) (.alt (.pack [(3,6,8)]) (.cut 8 (.tie 6 8 3) (.pack [(3,6,7)]))))))))) (.alt (.pack [(3,4,8),(0,3,8),(3,4,7),(0,3,7),(3,7,8),(2,4,7),(0,2,7),(1,4,7),(0,1,7),(2,4,8),(0,2,8),(1,4,8),(0,1,8)]) (.cut 4 (.cut 0 (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.cut 7 (.alt (.tie 0 7 3) (.alt (.tie 4 7 3) (.cut 8 (.alt (.tie 0 8 3) (.tie 4 8 3)) (.pack [(3,4,7),(0,3,7)])))) (.alt (.pack [(3,4,8),(0,3,8)]) (.cut 8 (.alt (.tie 0 8 3) (.tie 4 8 3)) (.pack [(3,4,7),(0,3,7)])))))) (.alt (.pack [(2,3,4),(1,4,7),(1,4,8),(3,7,8),(3,4,7),(2,4,7),(3,4,8),(2,4,8)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 4 7 3) (.cut 8 (.tie 4 8 3) (.pack [(3,4,7)])))) (.alt (.pack [(3,4,8)]) (.cut 8 (.tie 4 8 3) (.pack [(3,4,7)])))))) (.alt (.pack [(0,2,3),(0,1,7),(0,1,8),(3,7,8),(0,3,7),(0,2,7),(0,3,8),(0,2,8)]) (.cut 0 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 0 7 3) (.cut 8 (.tie 0 8 3) (.pack [(0,3,7)])))) (.alt (.pack [(0,3,8)]) (.cut 8 (.tie 0 8 3) (.pack [(0,3,7)])))) (.pack [(3,7,8)]))))))
theorem a0824 : certify 526568 t0824 = true := by decide +kernel
#print axioms a0824
end Formal384b.Q13NineWord
