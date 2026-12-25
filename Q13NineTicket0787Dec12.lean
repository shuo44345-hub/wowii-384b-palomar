module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0787 : Ticket := .alt (.pack [(0,6,7),(1,4,6),(1,6,7),(0,5,8),(1,6,8),(2,3,6),(0,7,8),(1,4,7),(1,7,8),(0,6,8),(0,3,6),(1,4,5),(0,3,5),(0,2,5)]) (.cut 1 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 1 5 2) (.cut 0 (.tie 0 1 2) (.pack [(1,7,8)])))) (.alt (.pack [(0,3,8)]) (.cut 7 (.alt (.tie 1 7 2) (.cut 6 (.tie 6 7 3) (.pack [(1,4,7)]))) (.pack [(1,4,6)])))) (.pack [(0,6,7)]))
theorem a0787 : certify 1720527 t0787 = true := by decide +kernel
#print axioms a0787
def t0788 : Ticket := .pack [(1,6,7),(1,6,8),(1,4,6)]
theorem a0788 : certify 1720559 t0788 = true := by decide +kernel
#print axioms a0788
def t0789 : Ticket := .pack [(0,6,7),(1,4,8),(1,4,7)]
theorem a0789 : certify 1721551 t0789 = true := by decide +kernel
#print axioms a0789
def t0790 : Ticket := .pack [(6,7,8)]
theorem a0790 : certify 1721583 t0790 = true := by decide +kernel
#print axioms a0790
def t0791 : Ticket := .alt (.pack [(2,7,8),(6,7,8),(0,1,6),(0,7,8),(0,3,6),(5,7,8),(4,7,8),(2,3,6),(0,2,3),(1,4,5),(2,6,8),(1,6,7),(0,2,8),(1,6,8),(0,1,7),(0,6,7),(2,5,7),(2,4,7),(1,5,6),(1,4,6),(0,2,7),(0,1,8),(3,5,8),(3,5,7),(3,4,8),(3,4,7),(2,5,8),(2,4,8),(1,5,8),(1,4,8)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 6 2) (.tie 0 6 3))) (.alt (.alt (.tie 0 6 4) (.tie 0 6 5)) (.alt (.tie 0 6 6) (.cut 3 (.alt (.tie 0 3 2) (.alt (.tie 3 6 2) (.cut 1 (.tie 1 3 2) (.pack [(0,3,6)])))) (.pack [(0,1,6),(2,6,8)]))))) (.alt (.pack [(1,6,8),(1,6,7),(3,6,8),(2,6,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 6 2) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 3 5 2)) (.alt (.tie 5 6 2) (.cut 1 (.tie 1 3 2) (.pack [(4,7,8)])))) (.alt (.pack [(1,4,8),(3,6,8),(2,3,6)]) (.cut 4 (.alt (.tie 4 6 2) (.cut 1 (.tie 1 3 2) (.pack [(5,7,8)]))) (.pack [(2,3,6),(1,5,8)])))))) (.alt (.pack [(2,6,8),(2,6,7),(0,1,6)]) (.cut 2 (.tie 2 6 3) (.pack [(1,4,5)]))))))) (.alt (.pack [(0,1,8),(0,1,7),(0,3,8),(0,2,7)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 1 (.alt (.tie 1 5 2) (.cut 3 (.alt (.tie 1 3 2) (.cut 2 (.tie 2 5 2) (.pack [(4,7,8)]))) (.pack [(0,1,5)]))) (.alt (.pack [(0,7,8),(4,7,8)]) (.cut 2 (.tie 2 5 2) (.pack [(4,7,8)]))))) (.alt (.pack [(1,4,8),(1,4,7),(2,4,7),(0,3,8)]) (.cut 4 (.cut 0 (.alt (.tie 0 4 2) (.cut 3 (.cut 1 (.tie 1 3 2) (.pack [(6,7,8)])) (.pack [(2,6,8)]))) (.pack [(3,6,8),(1,6,8),(1,6,7)])) (.pack [(0,2,3),(1,5,8)]))))))
theorem a0791 : certify 1589466 t0791 = true := by decide +kernel
#print axioms a0791
def t0792 : Ticket := .alt (.pack [(6,7,8),(0,1,8),(2,6,8),(0,1,7),(2,6,7),(0,7,8),(1,6,8),(1,6,7),(2,3,6),(3,6,8),(0,1,6),(0,3,8),(2,7,8),(0,2,8),(2,5,7),(2,4,7),(0,2,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 3 5 2) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 3 4 2)) (.alt (.tie 4 5 2) (.tie 4 5 3))) (.alt (.pack [(1,6,8),(1,6,7)]) (.cut 6 (.tie 3 6 3) (.pack [(0,7,8)])))))) (.alt (.pack [(2,3,6),(1,6,8),(1,6,7),(3,4,6),(1,4,8),(1,4,7)]) (.cut 6 (.alt (.tie 3 6 3) (.cut 4 (.tie 3 4 2) (.pack [(2,3,6)]))) (.pack [(0,1,7),(0,3,7)]))))) (.alt (.pack [(2,6,8),(0,1,6),(2,6,7),(1,4,5)]) (.cut 7 (.cut 1 (.tie 1 7 2) (.pack [(6,7,8),(0,7,8)])) (.pack [(1,6,8),(0,1,8)]))))
theorem a0792 : certify 1589498 t0792 = true := by decide +kernel
#print axioms a0792
def t0793 : Ticket := .alt (.pack [(0,1,8),(2,7,8),(0,3,6),(0,6,7),(6,7,8),(5,7,8),(4,7,8)]) (.cut 7 (.cut 3 (.tie 3 7 2) (.pack [(0,6,7)])) (.pack [(0,3,6)]))
theorem a0793 : certify 1590490 t0793 = true := by decide +kernel
#print axioms a0793
def t0794 : Ticket := .pack [(6,7,8),(0,1,7),(2,3,6),(0,7,8),(0,1,8)]
theorem a0794 : certify 1590522 t0794 = true := by decide +kernel
#print axioms a0794
end Formal384b.Q13NineWord
