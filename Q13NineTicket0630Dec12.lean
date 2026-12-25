module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0630 : Ticket := .pack [(0,7,8)]
theorem a0630 : certify 1704039 t0630 = true := by decide +kernel
#print axioms a0630
def t0631 : Ticket := .pack [(1,7,8),(0,6,7),(0,6,8),(3,7,8)]
theorem a0631 : certify 1705031 t0631 = true := by decide +kernel
#print axioms a0631
def t0632 : Ticket := .pack [(2,6,7),(2,6,8),(0,1,6),(2,3,6)]
theorem a0632 : certify 1705063 t0632 = true := by decide +kernel
#print axioms a0632
def t0633 : Ticket := .pack [(2,7,8),(0,6,7),(0,5,6)]
theorem a0633 : certify 1721415 t0633 = true := by decide +kernel
#print axioms a0633
def t0634 : Ticket := .pack [(6,7,8)]
theorem a0634 : certify 1721447 t0634 = true := by decide +kernel
#print axioms a0634
def t0635 : Ticket := .alt (.pack [(6,7,8),(4,7,8),(3,7,8),(0,7,8),(3,4,7),(2,3,4),(1,3,4)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 4 (.tie 4 6 2) (.pack [(3,7,8)]))) (.alt (.pack [(0,7,8)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 3 (.cap 0 [(3,1,0)]) (.cut 0 (.cap 0 [(0,1,0)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.cut 7 (.alt (.alt (.cap 0 [(7,1,0)]) (.tie 7 8 2)) (.alt (.tie 7 8 3) (.alt (.tie 7 8 4) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.tie 2 7 2)) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.tie 1 7 2)) (.cap 2 [(5,1,0),(7,2,0),(8,3,0)])))))) (.alt (.pack [(4,6,8)]) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 8 2)) (.alt (.tie 2 8 3) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.tie 1 2 3)) (.alt (.cap 2 [(1,1,0),(2,2,0),(8,3,0)]) (.cap 5 [(0,0,2),(2,3,0),(3,0,2),(4,0,2),(5,1,1),(6,0,2)]))))) (.alt (.pack [(4,6,8)]) (.cut 1 (.alt (.alt (.tie 1 8 2) (.tie 1 8 3)) (.alt (.cap 2 [(1,2,0),(2,1,0),(8,3,0)]) (.cap 5 [(0,0,2),(1,3,0),(3,0,2),(4,0,2),(5,1,1),(6,0,2)]))) (.pack [(4,6,8)]))))))) (.alt (.pack [(4,6,7),(2,4,6),(1,4,6)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 7 2)) (.alt (.tie 2 7 3) (.cut 1 (.tie 1 2 3) (.cap 5 [(0,0,2),(2,3,0),(3,0,2),(4,0,2),(5,1,1),(6,0,2)])))) (.alt (.pack [(4,6,7)]) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.tie 1 7 2)) (.alt (.tie 1 7 3) (.cap 5 [(0,0,2),(1,3,0),(3,0,2),(4,0,2),(5,1,1),(6,0,2)]))) (.alt (.pack [(4,6,7)]) (.cap 5 [(0,0,2),(3,0,2),(4,0,2),(5,1,1),(6,0,2),(7,2,0)])))))) (.alt (.pack [(2,4,6),(1,4,6)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 2 2) (.tie 1 2 3))) (.alt (.alt (.pack [(2,4,6)]) (.cap 5 [(0,0,2),(2,2,0),(3,0,2),(4,0,2),(5,0,2),(6,0,2)])) (.alt (.cap 5 [(0,0,2),(1,1,1),(2,2,0),(3,0,2),(4,0,2),(6,0,2)]) (.fee 6 (.pack [(0,7,8)]) (.fee 5 (.pack [(2,4,6)]) (.cap 5 [(0,0,2),(2,3,0),(3,0,2),(4,0,2),(5,1,2),(6,0,2)]))))))) (.alt (.pack [(1,4,6),(4,6,8)]) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.cap 5 [(0,0,2),(1,2,0),(3,0,2),(4,0,2),(5,0,2),(6,0,2)])) (.alt (.cap 5 [(0,0,2),(1,2,0),(2,1,1),(3,0,2),(4,0,2),(6,0,2)]) (.fee 6 (.pack [(0,7,8)]) (.fee 5 (.pack [(1,4,6)]) (.cap 5 [(0,0,2),(1,3,0),(3,0,2),(4,0,2),(5,1,2),(6,0,2)]))))) (.alt (.alt (.pack [(4,6,8)]) (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,2)])) (.alt (.cap 5 [(0,0,2),(3,0,2),(4,0,2),(5,0,2),(6,0,2),(7,0,2)]) (.fee 6 (.pack [(0,7,8)]) (.fee 4 (.pack [(3,7,8)]) (.fee 3 (.pack [(4,7,8)]) (.fee 0 (.pack [(6,7,8)]) (.fee 2 (.alt (.pack [(4,6,8),(4,6,7)]) (.fee 8 (.pack [(4,6,7)]) (.fee 7 (.pack [(4,6,8)]) (.fee 5 (.pack [(2,4,6)]) (.cap 4 [(0,0,2),(3,0,2),(4,0,2),(5,0,2),(6,0,2)]))))) (.fee 1 (.alt (.pack [(4,6,8),(4,6,7)]) (.fee 8 (.pack [(4,6,7)]) (.fee 7 (.pack [(4,6,8)]) (.fee 5 (.pack [(2,4,6)]) (.cap 4 [(0,0,2),(3,0,2),(4,0,2),(5,0,2),(6,0,2)]))))) (.alt (.cap 8 [(0,0,2),(1,2,3),(2,2,3),(3,0,2),(4,0,2),(5,0,2),(6,0,2),(7,1,3),(8,1,3)]) (.cap 4 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2)])))))))))))))))))))))))
theorem a0635 : certify 655436 t0635 = true := by decide +kernel
#print axioms a0635
def t0636 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(3,4,8),(2,3,4),(1,3,4),(3,4,7)]) (.cut 6 (.cut 0 (.tie 0 6 2) (.pack [(6,7,8)])) (.pack [(0,7,8)]))
theorem a0636 : certify 655468 t0636 = true := by decide +kernel
#print axioms a0636
def t0637 : Ticket := .alt (.pack [(6,7,8),(4,7,8),(4,6,8),(0,1,8),(0,2,6),(0,6,7),(2,3,8),(1,3,4),(0,1,7),(1,3,7),(3,6,7),(1,4,7),(1,4,8),(0,6,8),(0,7,8),(0,1,5),(3,6,8),(2,3,6),(2,4,6),(1,3,8)]) (.cut 7 (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 6 7 2)) (.alt (.tie 6 7 3) (.alt (.tie 6 7 5) (.cut 1 (.alt (.tie 1 6 2) (.alt (.tie 1 7 2) (.cut 4 (.alt (.tie 1 4 2) (.tie 4 6 3)) (.pack [(2,3,8)])))) (.pack [(4,7,8),(3,7,8)]))))) (.alt (.pack [(0,2,8)]) (.cut 0 (.tie 0 7 2) (.pack [(6,7,8)])))) (.pack [(0,1,8)]))
theorem a0637 : certify 656460 t0637 = true := by decide +kernel
#print axioms a0637
end Formal384b.Q13NineWord
