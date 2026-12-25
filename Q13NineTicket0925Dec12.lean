module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0925 : Ticket := .alt (.pack [(2,7,8),(1,6,8),(0,3,8),(6,7,8),(0,6,8),(0,6,7),(1,6,7),(1,2,6),(0,3,7),(0,4,6),(0,7,8),(0,2,8),(1,2,7),(1,3,6),(1,3,5),(1,2,8),(0,3,4),(5,7,8),(1,3,7),(0,2,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.alt (.tie 3 5 4) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 3 2) (.tie 1 3 3))) (.alt (.tie 1 3 4) (.alt (.tie 1 5 2) (.cut 4 (.alt (.tie 1 4 2) (.tie 3 4 3)) (.pack [(0,3,8),(0,6,8),(0,6,7),(0,3,7)]))))) (.alt (.pack [(2,7,8),(6,7,8),(2,6,8)]) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 3 3)) (.alt (.tie 0 5 2) (.alt (.tie 0 5 4) (.cut 7 (.tie 0 7 5) (.pack [(1,6,8)]))))) (.alt (.pack [(6,7,8),(4,6,8)]) (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.cut 7 (.alt (.tie 3 7 4) (.tie 5 7 2)) (.pack [(1,6,8)])))) (.pack [(3,4,5)]))))))))) (.alt (.pack [(1,2,8),(1,2,7),(1,3,8),(1,2,6),(2,7,8),(1,6,8),(1,6,7),(1,3,7),(2,4,8)]) (.cut 6 (.alt (.alt (.tie 3 6 2) (.tie 3 6 3)) (.alt (.tie 3 6 4) (.cut 2 (.alt (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.tie 2 3 4))) (.alt (.tie 2 6 3) (.alt (.tie 2 6 4) (.cut 4 (.alt (.alt (.tie 2 4 3) (.tie 3 4 2)) (.alt (.tie 3 4 3) (.cut 0 (.tie 0 4 2) (.pack [(1,6,7),(6,7,8)])))) (.pack [(1,2,6),(0,3,8)]))))) (.alt (.pack [(1,3,5),(1,6,8),(1,6,7),(1,3,8)]) (.cut 4 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 0 (.alt (.tie 0 3 2) (.tie 0 4 2)) (.pack [(1,6,7),(6,7,8)])))) (.pack [(1,2,6),(1,3,5)])))))) (.alt (.pack [(0,3,4),(0,7,8)]) (.cut 2 (.alt (.tie 2 3 2) (.tie 2 3 3)) (.pack [(1,3,5),(1,6,8),(1,6,7)]))))))) (.alt (.pack [(0,4,6),(1,2,5),(5,7,8)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.cut 7 (.alt (.tie 1 7 4) (.alt (.tie 4 7 2) (.cut 6 (.tie 4 6 3) (.pack [(0,7,8)])))) (.pack [(0,4,6)]))) (.pack [(2,4,5)])) (.pack [(0,3,8),(1,2,5)]))))
theorem a0925 : certify 1198355 t0925 = true := by decide +kernel
#print axioms a0925
def t0926 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(1,6,7),(1,6,8),(2,7,8),(0,3,8),(0,6,8),(0,3,4),(0,6,7),(0,3,7),(0,4,6)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.alt (.tie 3 5 4) (.cut 4 (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 2 (.alt (.alt (.tie 2 3 2) (.tie 2 4 2)) (.alt (.tie 2 4 3) (.tie 2 5 2))) (.pack [(1,6,8),(1,6,7)]))))) (.alt (.pack [(0,3,8),(0,3,7),(0,6,8),(0,6,7)]) (.cut 1 (.tie 1 3 2) (.pack [(6,7,8)]))))))) (.alt (.pack [(0,4,6),(0,7,8),(2,4,5)]) (.cut 4 (.alt (.tie 4 5 3) (.cut 2 (.tie 2 5 2) (.pack [(1,6,8)]))) (.pack [(1,2,5)]))))) (.alt (.pack [(0,3,4),(1,6,7),(1,2,8),(1,6,8),(1,2,7)]) (.cut 7 (.cut 4 (.tie 4 7 3) (.pack [(1,2,6)])) (.pack [(0,3,4)]))))
theorem a0926 : certify 1198387 t0926 = true := by decide +kernel
#print axioms a0926
def t0927 : Ticket := .alt (.pack [(6,7,8),(2,7,8),(1,6,7),(0,6,7),(1,6,8),(2,6,7),(1,7,8),(0,3,4),(0,7,8),(0,2,8),(1,2,8),(5,7,8),(2,6,8),(1,3,7),(1,2,7),(0,6,8),(0,4,6)]) (.cut 4 (.cut 0 (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.cut 3 (.alt (.alt (.tie 0 3 2) (.tie 0 3 3)) (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 6 (.tie 3 6 4) (.pack [(0,7,8)]))))) (.alt (.pack [(0,4,6),(5,7,8),(1,7,8)]) (.cut 5 (.tie 0 5 2) (.pack [(2,7,8)])))))) (.pack [(6,7,8)])) (.pack [(0,6,7),(0,6,8),(2,6,7)]))
theorem a0927 : certify 1199379 t0927 = true := by decide +kernel
#print axioms a0927
def t0928 : Ticket := .alt (.pack [(6,7,8),(1,6,7),(2,7,8),(2,4,6)]) (.cut 5 (.cut 2 (.alt (.tie 2 5 2) (.cut 4 (.alt (.tie 2 4 2) (.cut 6 (.tie 5 6 4) (.pack [(2,7,8)]))) (.pack [(3,6,7)]))) (.pack [(6,7,8)])) (.pack [(0,3,4)]))
theorem a0928 : certify 1199411 t0928 = true := by decide +kernel
#print axioms a0928
end Formal384b.Q13NineWord
