module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0815 : Ticket := .alt (.pack [(0,7,8),(0,3,7),(0,2,4),(2,7,8),(0,2,8),(3,7,8),(1,7,8),(2,6,7),(3,6,7),(2,6,8),(1,6,7),(3,6,8),(1,6,8),(0,3,8),(0,3,4),(0,1,4)]) (.cut 4 (.cut 3 (.alt (.tie 3 4 3) (.cut 2 (.alt (.alt (.tie 2 3 3) (.tie 2 3 5)) (.alt (.tie 2 4 3) (.cut 1 (.alt (.alt (.tie 1 2 3) (.tie 1 2 5)) (.alt (.tie 1 3 3) (.tie 1 3 5))) (.alt (.pack [(3,7,8),(2,7,8)]) (.cut 8 (.tie 4 8 2) (.pack [(3,6,7),(2,6,7)])))))) (.alt (.pack [(1,6,8),(3,6,8),(3,6,7),(1,6,7)]) (.cut 1 (.alt (.tie 1 3 3) (.cut 8 (.tie 4 8 2) (.pack [(3,6,7),(1,6,7)]))) (.alt (.pack [(3,6,8)]) (.cut 8 (.tie 4 8 2) (.pack [(3,6,7)]))))))) (.alt (.pack [(2,6,8),(1,6,8),(2,6,7),(1,6,7)]) (.cut 2 (.alt (.tie 2 4 3) (.cut 1 (.alt (.tie 1 2 3) (.cut 8 (.tie 4 8 2) (.pack [(2,6,7),(1,6,7)]))) (.alt (.pack [(2,6,8)]) (.cut 8 (.tie 4 8 2) (.pack [(2,6,7)]))))) (.alt (.pack [(1,6,8)]) (.cut 8 (.tie 4 8 2) (.pack [(1,6,7)])))))) (.alt (.pack [(0,3,7),(0,2,7),(0,1,7)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(0,3,8),(3,6,8)])) (.pack [(0,3,7),(3,6,7)]))))
theorem a0815 : certify 526567 t0815 = true := by decide +kernel
#print axioms a0815
def t0816 : Ticket := .alt (.pack [(1,7,8),(3,6,8),(2,6,8),(3,6,7),(2,7,8),(3,7,8),(2,6,7),(0,1,8)]) (.cut 4 (.cut 3 (.alt (.tie 3 4 3) (.cut 8 (.tie 3 8 3) (.pack [(3,6,7),(2,6,7)]))) (.pack [(2,6,8)])) (.pack [(1,3,7)]))
theorem a0816 : certify 527591 t0816 = true := by decide +kernel
#print axioms a0816
def t0817 : Ticket := .pack [(3,6,7),(2,7,8),(1,2,8),(3,7,8),(3,6,8),(6,7,8)]
theorem a0817 : certify 543975 t0817 = true := by decide +kernel
#print axioms a0817
def t0818 : Ticket := .pack [(3,6,7),(6,7,8),(2,6,7)]
theorem a0818 : certify 675047 t0818 = true := by decide +kernel
#print axioms a0818
end Formal384b.Q13NineWord
