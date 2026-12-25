module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0598 : Ticket := .pack [(1,7,8)]
theorem a0598 : certify 541765 t0598 = true := by decide +kernel
#print axioms a0598
def t0599 : Ticket := .pack [(6,7,8),(0,6,7),(0,6,8),(2,6,8)]
theorem a0599 : certify 541797 t0599 = true := by decide +kernel
#print axioms a0599
def t0600 : Ticket := .alt (.pack [(1,6,7),(0,6,7),(1,6,8),(2,7,8),(2,3,8),(0,2,7),(0,6,8),(3,7,8),(1,3,6),(0,7,8),(0,5,6),(0,2,8),(1,7,8),(0,2,6)]) (.cut 6 (.cut 3 (.alt (.tie 3 6 2) (.alt (.tie 3 6 3) (.cut 7 (.alt (.alt (.tie 3 7 2) (.tie 3 7 3)) (.alt (.tie 6 7 2) (.tie 6 7 3))) (.pack [(1,6,8)])))) (.pack [(1,4,8)])) (.pack [(1,7,8),(0,7,8)]))
theorem a0600 : certify 671813 t0600 = true := by decide +kernel
#print axioms a0600
def t0601 : Ticket := .pack [(0,7,8),(6,7,8),(0,6,8),(1,6,8)]
theorem a0601 : certify 671845 t0601 = true := by decide +kernel
#print axioms a0601
def t0602 : Ticket := .pack [(6,7,8),(1,6,7),(2,6,8)]
theorem a0602 : certify 672869 t0602 = true := by decide +kernel
#print axioms a0602
def t0603 : Ticket := .alt (.pack [(1,7,8),(6,7,8),(1,5,8),(0,4,8),(1,6,7),(0,6,7),(1,6,8),(0,2,6),(1,3,6),(0,5,8),(1,4,8),(0,6,8),(1,5,7),(0,4,7),(1,4,7),(0,5,7),(2,3,6)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 6 2) (.cut 2 (.tie 2 6 2) (.pack [(0,6,8),(0,6,7)])))) (.alt (.pack [(1,6,7),(1,6,8),(1,5,8),(1,4,8)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 6 7 2) (.cut 5 (.tie 5 6 2) (.pack [(1,4,8)])))) (.alt (.pack [(1,6,8),(0,6,8)]) (.cut 8 (.tie 6 8 2) (.pack [(2,3,6)]))))))) (.alt (.pack [(1,7,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.tie 2 3 2) (.cut 1 (.alt (.tie 1 2 2) (.cut 0 (.tie 0 3 2) (.pack [(6,7,8)]))) (.alt (.pack [(6,7,8)]) (.cut 0 (.tie 0 3 2) (.pack [(6,7,8)]))))) (.alt (.pack [(0,5,8),(0,6,7),(0,4,8)]) (.cut 1 (.tie 1 3 2) (.pack [(3,6,8),(3,6,7)]))))) (.alt (.pack [(1,5,8),(1,6,7),(1,4,8)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 0 7 2) (.cut 8 (.tie 0 8 2) (.pack [(1,6,7)])))) (.alt (.pack [(0,2,6)]) (.cut 8 (.alt (.tie 0 8 2) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 2 (.cap 0 [(2,1,0)]) (.cut 1 (.tie 0 1 2) (.cap 2 [(0,2,0),(3,1,0),(8,3,0)])))))) (.alt (.pack [(0,6,7),(1,6,7)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 2 (.cap 0 [(2,1,0)]) (.cut 1 (.tie 0 1 2) (.cap 5 [(0,2,0),(3,1,1),(4,0,2),(5,0,2),(6,0,2),(7,0,2)])))))))))) (.alt (.pack [(2,6,8),(6,7,8),(2,6,7)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.alt (.tie 1 8 2) (.cut 7 (.cap 0 [(7,1,0)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 2 (.cap 0 [(2,1,0)]) (.cap 2 [(1,2,0),(2,1,0),(8,3,0)]))))))) (.alt (.pack [(1,6,7)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 1 7 2)) (.alt (.pack [(1,6,8)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 2 (.cap 0 [(2,1,0)]) (.cap 5 [(1,2,0),(2,1,1),(4,0,2),(5,0,2),(6,0,2),(7,0,2)]))))))))) (.alt (.pack [(6,7,8)]) (.cut 8 (.cap 0 [(8,1,0)]) (.cut 7 (.cap 0 [(7,1,0)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 2 (.cap 0 [(2,1,0)]) (.alt (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,2)]) (.alt (.cap 5 [(1,0,2),(2,0,2),(4,0,2),(5,0,2),(6,0,2),(7,0,2)]) (.cap 5 [(0,0,2),(3,0,2),(4,0,2),(5,0,2),(6,0,2),(7,0,2)]))))))))))))))))
theorem a0603 : certify 1572933 t0603 = true := by decide +kernel
#print axioms a0603
def t0604 : Ticket := .pack [(0,7,8)]
theorem a0604 : certify 1572965 t0604 = true := by decide +kernel
#print axioms a0604
def t0605 : Ticket := .pack [(6,7,8)]
theorem a0605 : certify 1573989 t0605 = true := by decide +kernel
#print axioms a0605
end Formal384b.Q13NineWord
