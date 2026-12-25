module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0880 : Ticket := .alt (.pack [(0,7,8),(2,6,8),(1,6,7),(1,6,8),(0,3,6),(2,6,7),(0,3,7),(3,6,8),(3,6,7),(2,7,8),(1,7,8),(0,3,8),(2,4,8),(2,4,7),(1,4,8),(0,3,5),(3,4,8),(1,4,7)]) (.cut 4 (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 4 2) (.tie 3 4 3))) (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 2 (.tie 2 3 2) (.pack [(1,6,8)]))))) (.alt (.pack [(0,7,8),(2,6,7),(1,6,7),(2,6,8),(1,6,8)]) (.cut 2 (.alt (.alt (.tie 2 4 2) (.tie 2 4 3)) (.alt (.tie 2 5 2) (.alt (.tie 2 5 3) (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 4 2) (.tie 1 5 2))) (.pack [(2,4,5)]))))) (.alt (.pack [(1,4,5),(1,6,7),(1,6,8)]) (.cut 1 (.tie 1 5 2) (.pack [(3,6,8)])))))))) (.alt (.pack [(0,3,6),(0,3,7),(0,3,8),(2,4,7),(1,4,7),(2,4,8),(1,4,8)]) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 6 (.alt (.alt (.tie 3 6 2) (.tie 3 6 3)) (.alt (.tie 4 6 2) (.cut 8 (.tie 4 8 3) (.pack [(0,3,7)])))) (.alt (.pack [(2,4,8),(2,4,7),(0,3,8)]) (.cut 8 (.alt (.tie 3 8 3) (.tie 4 8 3)) (.pack [(0,3,7),(0,3,6)])))))) (.pack [(0,7,8),(0,2,6),(0,1,6)])))) (.alt (.pack [(0,3,5),(2,6,8),(2,6,7),(1,6,8),(1,6,7),(2,7,8),(1,7,8),(0,2,5),(0,1,5)]) (.cut 7 (.cut 0 (.alt (.tie 0 7 2) (.tie 0 7 4)) (.pack [(2,7,8),(2,5,7),(1,7,8),(1,5,7)])) (.pack [(0,3,5)]))))
theorem a0880 : certify 1575147 t0880 = true := by decide +kernel
#print axioms a0880
def t0881 : Ticket := .alt (.pack [(1,7,8),(0,3,6),(2,6,8),(2,6,7),(2,7,8),(2,4,8),(1,6,8),(0,3,5)]) (.cut 5 (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 4 5 2) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.tie 3 4 2)) (.alt (.tie 3 5 2) (.tie 3 5 3))) (.alt (.pack [(0,7,8),(2,6,7),(2,6,8)]) (.cut 2 (.tie 2 5 2) (.pack [(1,7,8)])))))) (.alt (.pack [(1,7,8),(2,7,8),(0,1,5),(2,6,8)]) (.cut 0 (.alt (.tie 0 5 2) (.alt (.tie 0 5 3) (.cut 3 (.alt (.tie 0 3 2) (.alt (.tie 3 5 2) (.tie 3 5 3))) (.pack [(0,7,8),(2,6,8),(2,6,7)])))) (.pack [(2,6,8),(2,6,7),(2,5,6)])))) (.alt (.pack [(0,3,6),(1,4,8)]) (.cut 8 (.cut 4 (.tie 4 8 3) (.pack [(1,3,7)])) (.pack [(0,3,6)]))))
theorem a0881 : certify 1576139 t0881 = true := by decide +kernel
#print axioms a0881
def t0882 : Ticket := .alt (.pack [(2,6,8),(2,6,7),(0,3,6),(3,6,8),(3,6,7),(2,7,8),(1,4,7),(0,7,8),(1,4,8),(0,3,8),(0,3,7)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.tie 3 5 3))) (.alt (.pack [(0,7,8)]) (.cut 2 (.tie 2 5 2) (.pack [(3,6,8)])))))) (.pack [(1,7,8),(2,7,8),(2,6,8),(2,6,7)])) (.pack [(0,3,7),(0,3,8)]))
theorem a0882 : certify 1576171 t0882 = true := by decide +kernel
#print axioms a0882
def t0883 : Ticket := .alt (.pack [(2,7,8),(2,6,8),(2,6,7),(0,3,6),(1,6,8),(1,7,8)]) (.cut 5 (.cut 3 (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 4 (.alt (.tie 3 4 2) (.tie 4 5 2)) (.pack [(2,7,8),(1,7,8)])))) (.pack [(0,7,8),(6,7,8),(2,6,8),(2,6,7)])) (.pack [(0,3,6)]))
theorem a0883 : certify 1592523 t0883 = true := by decide +kernel
#print axioms a0883
def t0884 : Ticket := .alt (.pack [(2,6,7),(2,6,8),(3,6,7),(6,7,8),(3,6,8),(2,4,8),(2,4,7)]) (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(3,6,7)])) (.pack [(2,4,7)]))
theorem a0884 : certify 1592555 t0884 = true := by decide +kernel
#print axioms a0884
def t0885 : Ticket := .alt (.pack [(0,2,6),(1,6,8),(0,3,5),(2,6,8),(2,6,7),(0,3,6),(1,6,7),(2,7,8),(0,6,7),(0,6,8),(1,7,8),(0,3,7),(0,1,6),(2,4,8),(3,4,8),(1,4,8)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 2 (.alt (.alt (.tie 2 4 2) (.alt (.tie 2 4 3) (.tie 2 4 4))) (.alt (.tie 2 5 2) (.alt (.tie 2 5 3) (.cut 1 (.alt (.alt (.tie 1 2 2) (.tie 1 2 4)) (.alt (.tie 1 4 2) (.tie 1 5 2))) (.pack [(2,6,8),(2,6,7)]))))) (.alt (.pack [(1,6,8),(1,6,7),(1,7,8)]) (.cut 6 (.alt (.tie 4 6 3) (.tie 5 6 2)) (.pack [(1,7,8)])))))) (.alt (.pack [(0,3,5),(2,7,8)]) (.cut 0 (.tie 0 5 2) (.pack [(3,7,8),(2,5,8),(2,5,7),(1,5,8),(1,5,7)]))))) (.alt (.pack [(0,3,6),(0,3,8),(0,3,7),(0,2,6)]) (.cut 6 (.cut 0 (.alt (.tie 0 6 2) (.alt (.tie 0 6 3) (.cut 7 (.alt (.tie 0 7 4) (.alt (.tie 6 7 3) (.cut 4 (.tie 0 4 3) (.pack [(0,3,5)])))) (.pack [(0,3,6),(0,2,6)])))) (.alt (.pack [(3,7,8),(2,6,7),(1,6,7),(2,6,8),(1,6,8)]) (.cut 8 (.alt (.tie 6 8 3) (.cut 7 (.tie 6 7 3) (.pack [(2,6,8),(1,6,8)]))) (.pack [(0,3,7),(2,6,7),(1,6,7)])))) (.pack [(2,7,8),(1,7,8)]))))
theorem a0885 : certify 1706187 t0885 = true := by decide +kernel
#print axioms a0885
end Formal384b.Q13NineWord
