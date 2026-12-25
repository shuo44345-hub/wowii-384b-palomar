module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0307 : Ticket := .alt (.pack [(2,3,6),(5,7,8),(3,4,8),(3,5,8),(3,4,7),(1,2,6),(0,2,6),(3,5,7),(3,5,6),(2,6,8),(2,3,5),(6,7,8),(4,7,8),(3,4,5),(1,7,8),(1,5,7),(0,7,8),(0,5,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 2 3 2) (.cut 7 (.alt (.tie 2 7 3) (.cut 1 (.alt (.tie 1 2 3) (.alt (.tie 1 3 2) (.cut 6 (.alt (.tie 1 6 3) (.tie 2 6 4)) (.alt (.pack [(3,5,7),(3,5,8),(3,4,7)]) (.cut 5 (.tie 2 5 4) (.pack [(3,4,8)])))))) (.alt (.pack [(0,5,8),(0,4,8),(0,2,8)]) (.cut 0 (.alt (.tie 0 2 3) (.alt (.tie 0 3 2) (.cut 6 (.tie 0 6 3) (.pack [(3,5,7),(3,5,8)])))) (.alt (.pack [(3,4,5)]) (.cut 5 (.alt (.alt (.tie 2 5 3) (.tie 2 5 4)) (.alt (.tie 3 5 2) (.tie 5 7 4))) (.alt (.pack [(1,4,8),(1,4,7)]) (.cut 6 (.tie 2 6 3) (.pack [(3,5,7)]))))))))) (.alt (.pack [(2,3,6)]) (.cut 8 (.alt (.tie 2 8 3) (.cut 6 (.cut 5 (.alt (.tie 2 5 4) (.alt (.tie 5 6 4) (.tie 5 8 6))) (.alt (.pack [(3,4,7)]) (.cut 4 (.alt (.tie 4 6 4) (.tie 4 8 6)) (.pack [(0,1,2)])))) (.pack [(3,5,8)]))) (.pack [(2,3,6)])))))) (.alt (.pack [(3,6,7),(3,5,6),(3,6,8),(3,4,6),(3,5,8),(3,4,8)]) (.cut 5 (.alt (.tie 3 5 2) (.cut 4 (.alt (.tie 3 4 2) (.alt (.tie 4 5 3) (.tie 4 5 4))) (.pack [(0,1,5)]))) (.pack [(0,1,4)]))))) (.alt (.pack [(5,7,8),(2,6,8),(6,7,8),(4,7,8)]) (.cut 1 (.cut 0 (.tie 0 1 2) (.pack [(1,2,6),(1,5,7),(1,4,7)])) (.pack [(0,2,6),(0,5,7),(0,4,7)]))))
theorem a0307 : certify 1848484 t0307 = true := by decide +kernel
#print axioms a0307
def t0308 : Ticket := .alt (.pack [(6,7,8),(2,3,6),(1,3,5),(0,2,4),(5,7,8),(4,7,8),(3,5,6),(2,4,6),(1,7,8),(0,7,8),(1,4,7),(1,3,6),(0,5,7),(0,2,6)]) (.cut 1 (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 1 4) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 0 3 2) (.tie 0 3 3))) (.alt (.alt (.tie 0 3 4) (.tie 1 3 2)) (.alt (.tie 1 3 3) (.cut 5 (.alt (.tie 1 5 3) (.cut 7 (.alt (.tie 5 7 6) (.cut 6 (.tie 6 7 10) (.pack [(2,3,7)]))) (.pack [(2,3,6)]))) (.pack [(1,3,8),(1,3,7)]))))) (.alt (.pack [(5,6,8),(2,6,7),(2,6,8),(6,7,8)]) (.cut 2 (.alt (.tie 0 2 2) (.cut 4 (.alt (.tie 0 4 3) (.cut 7 (.cut 6 (.tie 6 7 10) (.pack [(2,3,7)])) (.pack [(2,3,6)]))) (.pack [(0,2,6)]))) (.pack [(4,7,8),(6,7,8)])))))) (.pack [(1,3,5),(2,4,8),(1,4,7)])) (.pack [(0,2,4),(3,5,8),(0,5,7)]))
theorem a0308 : certify 1877092 t0308 = true := by decide +kernel
#print axioms a0308
def t0309 : Ticket := .alt (.pack [(6,7,8),(3,6,7),(3,6,8),(2,6,8),(2,6,7),(1,3,5),(0,3,5),(5,7,8),(4,7,8),(1,2,4),(0,2,4),(1,5,7),(1,4,7),(0,5,7),(0,4,7),(3,7,8),(1,5,8),(1,4,8)]) (.cut 1 (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 1 4) (.alt (.tie 0 1 5) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 0 3 2) (.tie 0 3 3))) (.alt (.tie 1 3 2) (.alt (.tie 1 3 3) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 0 2 2) (.tie 0 2 3))) (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.tie 2 3 2)))) (.alt (.pack [(3,6,7),(1,4,8),(0,4,8),(3,6,8),(1,4,7),(0,4,7)]) (.cut 5 (.tie 3 5 2) (.pack [(3,6,8)]))))))) (.alt (.pack [(2,6,7),(1,5,8),(0,5,8),(1,5,7),(0,5,7)]) (.cut 2 (.alt (.alt (.tie 0 2 2) (.tie 0 2 3)) (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.cut 4 (.tie 2 4 2) (.pack [(2,6,8)]))))) (.pack [(4,6,8),(4,6,7)]))))))) (.pack [(1,3,5),(1,2,4)])) (.pack [(0,3,5),(0,2,4)]))
theorem a0309 : certify 1879073 t0309 = true := by decide +kernel
#print axioms a0309
end Formal384b.Q13NineWord
