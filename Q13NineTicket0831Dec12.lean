module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0831 : Ticket := .alt (.pack [(1,7,8),(3,6,8),(2,6,8),(0,3,8),(3,6,7),(0,1,7),(2,6,7),(0,1,8),(6,7,8),(1,6,8),(0,2,8),(0,3,7),(0,2,7),(3,4,6),(2,4,6),(1,6,7)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.tie 0 4 2)) (.alt (.pack [(3,6,8),(2,6,8),(3,6,7),(2,6,7)]) (.cut 3 (.alt (.tie 0 3 2) (.cut 2 (.alt (.tie 2 3 3) (.cut 7 (.alt (.tie 2 7 3) (.tie 3 7 3)) (.pack [(3,6,8),(2,6,8)]))) (.alt (.pack [(3,4,6),(3,6,7),(3,6,8),(6,7,8)]) (.cut 8 (.tie 3 8 3) (.pack [(0,1,7),(3,6,7)]))))) (.alt (.pack [(2,4,6),(2,6,7),(2,6,8),(6,7,8)]) (.cut 6 (.tie 0 6 2) (.alt (.pack [(0,3,7)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(2,6,8),(0,3,8)])) (.pack [(2,6,7),(0,3,7)]))))))))) (.alt (.pack [(1,7,8)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.cut 8 (.alt (.tie 2 8 3) (.tie 3 8 3)) (.pack [(0,1,7)])))) (.alt (.pack [(3,6,8),(3,6,7),(6,7,8)]) (.cut 8 (.tie 3 8 3) (.pack [(0,1,7)])))) (.alt (.pack [(2,6,8),(2,6,7),(6,7,8)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(2,6,8)])) (.pack [(0,1,7)]))))))
theorem a0831 : certify 1051880 t0831 = true := by decide +kernel
#print axioms a0831
def t0832 : Ticket := .alt (.pack [(2,7,8),(1,7,8),(3,4,6),(0,3,6),(3,6,7),(3,6,8)]) (.cut 2 (.cut 1 (.tie 1 2 2) (.pack [(2,7,8)])) (.pack [(1,7,8)]))
theorem a0832 : certify 1068232 t0832 = true := by decide +kernel
#print axioms a0832
def t0833 : Ticket := .alt (.pack [(2,7,8),(3,4,6),(3,6,8),(3,6,7),(1,7,8),(6,7,8),(0,2,7),(2,6,8),(0,1,7)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 4 2) (.cut 5 (.alt (.tie 4 5 3) (.cut 2 (.tie 2 5 2) (.pack [(1,7,8)]))) (.pack [(3,4,6)])))) (.alt (.pack [(2,7,8),(1,7,8)]) (.cut 5 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 2 (.tie 2 5 2) (.pack [(1,7,8)])))) (.pack [(3,4,6)]))))) (.alt (.pack [(3,6,8),(3,6,7),(2,6,8)]) (.cut 8 (.cut 6 (.tie 6 8 4) (.pack [(2,4,7)])) (.pack [(0,2,7)]))))
theorem a0833 : certify 1068264 t0833 = true := by decide +kernel
#print axioms a0833
def t0834 : Ticket := .alt (.pack [(6,7,8),(3,7,8),(2,7,8),(1,7,8),(3,4,6),(0,2,6),(2,4,6),(0,3,6),(1,4,6),(0,1,6)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 4 2) (.tie 0 4 3))) (.alt (.pack [(3,4,6),(2,4,6),(1,4,6)]) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.tie 3 4 3) (.cut 2 (.tie 2 4 3) (.pack [(1,7,8)]))) (.alt (.pack [(2,7,8),(1,7,8)]) (.cut 2 (.tie 2 4 3) (.pack [(1,7,8)])))))) (.alt (.pack [(3,4,6),(2,4,6),(1,4,6)]) (.cut 6 (.tie 4 6 3) (.pack [(3,7,8),(2,7,8),(1,7,8)]))))))) (.alt (.pack [(0,3,6),(0,2,6),(0,1,6),(3,6,7)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 0 5 2)) (.alt (.tie 0 5 3) (.cut 3 (.alt (.tie 0 3 3) (.cut 2 (.tie 0 2 3) (.pack [(1,7,8)]))) (.alt (.pack [(2,7,8),(1,7,8)]) (.cut 2 (.tie 0 2 3) (.pack [(1,7,8)])))))) (.alt (.pack [(0,3,6),(0,2,6),(0,1,6)]) (.cut 6 (.tie 0 6 3) (.pack [(3,7,8),(2,7,8),(1,7,8)]))))) (.alt (.pack [(3,6,7),(1,2,7)]) (.cut 8 (.cut 7 (.tie 7 8 4) (.pack [(3,4,6),(0,3,6),(2,4,6),(0,2,6)])) (.pack [(3,4,6),(0,3,6),(2,4,6),(0,2,6)]))))))
theorem a0834 : certify 1199304 t0834 = true := by decide +kernel
#print axioms a0834
def t0835 : Ticket := .pack [(6,7,8),(3,7,8),(3,4,6),(2,7,8),(1,7,8),(2,4,6)]
theorem a0835 : certify 1199336 t0835 = true := by decide +kernel
#print axioms a0835
end Formal384b.Q13NineWord
