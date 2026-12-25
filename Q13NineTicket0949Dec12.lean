module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0949 : Ticket := .alt (.pack [(1,7,8),(0,2,6),(4,7,8),(0,7,8),(1,3,6),(3,4,8),(3,4,7),(1,6,8),(2,4,8),(0,6,8),(3,7,8),(2,4,7),(1,6,7),(0,6,7),(0,1,6),(2,7,8),(3,4,5),(2,4,5),(0,1,5),(1,4,8),(1,3,5),(0,4,8),(0,1,8)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 5 6 2)) (.alt (.tie 5 6 3) (.cut 4 (.alt (.alt (.tie 4 5 3) (.tie 4 6 3)) (.alt (.tie 4 6 4) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.tie 3 5 2)) (.alt (.pack [(1,7,8)]) (.cut 1 (.alt (.tie 1 4 4) (.cut 0 (.tie 0 1 2) (.pack [(2,7,8)]))) (.alt (.pack [(3,7,8)]) (.cut 7 (.tie 5 7 2) (.pack [(3,6,8)])))))))) (.alt (.pack [(3,7,8),(2,7,8)]) (.cut 1 (.cut 0 (.tie 0 1 2) (.pack [(2,7,8)])) (.pack [(3,7,8)])))))) (.alt (.pack [(1,7,8),(0,7,8),(0,1,5),(3,7,8),(1,3,5),(2,7,8)]) (.cut 3 (.alt (.tie 3 5 2) (.cut 2 (.tie 2 3 2) (.pack [(0,7,8)]))) (.pack [(1,7,8)]))))) (.alt (.pack [(1,3,6),(0,2,6),(3,4,8),(2,4,8),(3,4,7),(2,4,7),(1,4,8),(1,4,7),(0,4,8),(0,4,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.tie 2 3 2)) (.alt (.pack [(3,4,7),(0,4,8),(3,4,8),(0,7,8)]) (.cut 6 (.tie 3 6 2) (.pack [(0,7,8)]))))) (.alt (.pack [(2,4,7),(4,7,8),(1,4,8),(2,4,8),(1,7,8)]) (.cut 8 (.cut 6 (.alt (.tie 6 8 2) (.cut 7 (.tie 6 7 2) (.pack [(2,4,8)]))) (.pack [(1,7,8)])) (.pack [(2,4,7),(1,3,6)]))))))
theorem a0949 : certify 1575245 t0949 = true := by decide +kernel
#print axioms a0949
def t0950 : Ticket := .alt (.pack [(0,7,8),(1,3,6),(1,7,8),(4,7,8),(1,6,8),(2,6,8),(1,6,7),(2,6,7),(0,1,5),(3,4,5),(2,4,8),(3,7,8)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 3 2)) (.alt (.tie 2 5 2) (.alt (.tie 2 5 3) (.cut 4 (.alt (.tie 2 4 2) (.alt (.tie 3 4 2) (.tie 4 5 2))) (.pack [(0,2,5)]))))) (.alt (.pack [(0,7,8),(0,6,8),(0,6,7)]) (.cut 4 (.tie 3 4 2) (.pack [(0,7,8),(2,6,8)])))))) (.alt (.pack [(1,6,8),(1,6,7)]) (.cut 2 (.alt (.tie 2 5 2) (.alt (.tie 2 5 3) (.cut 4 (.alt (.tie 2 4 2) (.tie 4 5 2)) (.pack [(0,7,8)])))) (.pack [(0,6,7),(4,6,8)]))))) (.alt (.pack [(1,3,6),(0,2,6)]) (.cut 8 (.cut 6 (.cut 3 (.tie 3 6 2) (.pack [(1,6,8)])) (.pack [(2,4,8)])) (.pack [(1,3,6)]))))
theorem a0950 : certify 1575277 t0950 = true := by decide +kernel
#print axioms a0950
def t0951 : Ticket := .alt (.pack [(1,7,8),(0,7,8),(0,1,7),(1,3,6),(4,7,8),(2,6,8),(3,6,8),(0,2,6),(6,7,8),(3,7,8),(3,6,7),(2,6,7),(1,6,7),(0,6,7)]) (.cut 4 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.tie 3 4 3) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.tie 2 5 2))) (.pack [(0,6,8),(0,6,7)])))) (.pack [(1,6,8),(1,6,7)])))) (.alt (.pack [(1,3,6),(1,3,8),(2,4,8)]) (.cut 8 (.alt (.tie 4 8 5) (.cut 7 (.alt (.tie 7 8 5) (.cut 6 (.tie 6 7 4) (.pack [(1,3,7)]))) (.pack [(0,1,8)]))) (.pack [(0,1,7)])))) (.pack [(1,3,5),(0,2,5),(2,3,6)]))
theorem a0951 : certify 1576301 t0951 = true := by decide +kernel
#print axioms a0951
def t0952 : Ticket := .alt (.pack [(0,6,8),(0,6,7),(1,3,6),(4,7,8),(0,2,6),(1,7,8),(0,7,8),(2,7,8),(0,2,7),(3,4,8),(0,2,5),(2,4,7),(2,4,8),(2,4,5),(3,4,7),(1,4,8),(3,7,8),(0,2,8),(1,4,7),(0,1,6)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 5 2) (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.tie 2 5 2))) (.pack [(4,7,8),(0,7,8)])))) (.alt (.pack [(1,6,8),(1,6,7)]) (.cut 2 (.tie 2 5 2) (.pack [(4,7,8),(0,7,8)]))))) (.alt (.pack [(2,4,8),(2,4,7),(1,3,6)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.cut 3 (.tie 3 6 2) (.pack [(4,7,8),(1,4,8)]))) (.pack [(0,2,7)])) (.pack [(1,3,6)]))))
theorem a0952 : certify 1591629 t0952 = true := by decide +kernel
#print axioms a0952
def t0953 : Ticket := .alt (.pack [(0,7,8),(1,3,6),(0,6,7),(0,6,8),(1,7,8),(1,6,7),(2,7,8),(6,7,8),(2,6,8),(2,6,7)]) (.cut 5 (.cut 1 (.alt (.tie 1 5 2) (.alt (.tie 1 5 3) (.cut 3 (.alt (.tie 1 3 2) (.alt (.tie 3 5 2) (.cut 4 (.tie 1 4 2) (.pack [(1,7,8)])))) (.pack [(1,6,8)])))) (.pack [(3,6,7),(0,6,7),(0,6,8)])) (.pack [(1,3,6)]))
theorem a0953 : certify 1591661 t0953 = true := by decide +kernel
#print axioms a0953
def t0954 : Ticket := .alt (.pack [(0,6,7),(0,6,8),(3,4,6),(0,2,6),(1,7,8),(2,4,7),(0,7,8),(6,7,8)]) (.cut 8 (.cut 6 (.cut 3 (.tie 3 6 2) (.pack [(4,6,7)])) (.pack [(3,4,8)])) (.pack [(3,4,6)]))
theorem a0954 : certify 1592653 t0954 = true := by decide +kernel
#print axioms a0954
def t0955 : Ticket := .pack [(0,6,7),(3,6,7),(6,7,8),(2,4,8)]
theorem a0955 : certify 1592685 t0955 = true := by decide +kernel
#print axioms a0955
end Formal384b.Q13NineWord
