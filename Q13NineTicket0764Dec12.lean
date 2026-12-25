module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0764 : Ticket := .alt (.pack [(0,7,8),(1,6,8),(1,6,7),(1,4,8),(0,1,7),(3,7,8),(1,4,7),(3,6,7),(1,4,5),(0,1,8),(2,6,7),(2,3,6),(3,6,8),(2,7,8),(0,1,6),(3,4,7),(0,3,8)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 4 2) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 1 5 2) (.tie 4 5 3))) (.alt (.pack [(0,1,6),(1,4,8)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 1 7 2) (.cut 6 (.alt (.tie 4 6 3) (.tie 6 7 3)) (.pack [(3,7,8)])))) (.alt (.pack [(1,6,8)]) (.cut 6 (.tie 4 6 3) (.pack [(3,7,8)])))))))) (.alt (.pack [(0,7,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 4 2) (.cut 2 (.tie 2 3 2) (.pack [(3,6,8)])))) (.alt (.pack [(2,6,7),(2,6,8)]) (.cut 2 (.tie 2 4 2) (.pack [(3,6,7)]))))))) (.alt (.pack [(1,6,8),(0,1,5),(2,3,6),(3,7,8),(2,7,8),(1,6,7)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.tie 6 7 4)) (.pack [(3,7,8)])) (.pack [(1,6,8)]))))
theorem a0764 : certify 1573102 t0764 = true := by decide +kernel
#print axioms a0764
def t0765 : Ticket := .alt (.pack [(0,6,8),(0,6,7),(0,1,5),(1,4,8),(1,4,7),(0,1,6),(3,7,8),(2,3,6),(1,7,8),(0,1,7),(0,4,6),(0,7,8),(0,1,8),(3,6,7),(2,6,7),(2,7,8),(0,3,6),(0,2,6),(3,6,8),(2,6,8)]) (.cut 1 (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 1 2)) (.alt (.tie 0 1 3) (.alt (.tie 0 1 4) (.cut 7 (.alt (.alt (.tie 0 7 2) (.tie 1 7 3)) (.alt (.tie 1 7 4) (.alt (.tie 1 7 5) (.cut 4 (.alt (.tie 0 4 3) (.tie 4 7 3)) (.pack [(0,1,5)]))))) (.pack [(0,6,8)]))))) (.alt (.pack [(1,7,8),(6,7,8)]) (.cut 5 (.alt (.tie 1 5 2) (.cut 3 (.tie 3 5 2) (.pack [(2,6,8),(1,6,8)]))) (.pack [(1,4,7),(0,1,8)])))) (.alt (.pack [(0,5,8),(4,7,8)]) (.cut 6 (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(1,7,8)])) (.pack [(0,1,8)])) (.pack [(0,7,8)]))))
theorem a0765 : certify 1574094 t0765 = true := by decide +kernel
#print axioms a0765
def t0766 : Ticket := .pack [(6,7,8),(0,7,8),(0,6,8),(0,6,7)]
theorem a0766 : certify 1574126 t0766 = true := by decide +kernel
#print axioms a0766
def t0767 : Ticket := .alt (.pack [(2,7,8),(0,1,6),(3,6,8),(0,7,8),(3,6,7),(0,2,8),(0,2,7),(4,7,8),(3,7,8),(0,6,7),(0,1,5),(1,6,7),(3,4,8),(3,4,7),(2,3,6),(2,6,8),(1,6,8),(0,6,8),(3,5,6),(2,4,7),(1,7,8),(1,4,8),(1,4,5),(6,7,8),(2,4,8),(1,4,6),(0,5,8),(0,3,6)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 1 5 2) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 5 2) (.alt (.tie 0 5 3) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 0 4 3)) (.alt (.tie 1 4 2) (.alt (.tie 4 5 2) (.cut 7 (.tie 0 7 5) (.pack [(3,6,8)]))))) (.alt (.pack [(3,6,8),(3,6,7)]) (.cut 6 (.alt (.tie 0 6 3) (.alt (.tie 1 6 3) (.tie 5 6 2))) (.pack [(0,7,8)]))))))) (.alt (.pack [(1,6,8),(1,6,7)]) (.cut 4 (.alt (.tie 1 4 2) (.tie 4 5 2)) (.pack [(3,6,8),(3,6,7)])))))) (.alt (.pack [(0,1,6),(1,4,8),(2,3,6)]) (.cut 7 (.alt (.tie 1 7 2) (.alt (.tie 1 7 4) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.tie 1 3 2)) (.alt (.tie 3 7 2) (.cut 4 (.tie 1 4 2) (.pack [(2,7,8)])))) (.alt (.pack [(2,7,8),(2,4,7)]) (.cut 6 (.cut 0 (.tie 0 6 2) (.pack [(3,6,7)])) (.pack [(3,7,8)])))))) (.pack [(0,1,6)]))))) (.alt (.pack [(0,6,8),(0,6,7),(0,5,8)]) (.cut 4 (.cut 2 (.alt (.tie 2 4 2) (.cut 7 (.alt (.tie 2 7 3) (.cut 5 (.tie 4 5 2) (.pack [(0,3,6)]))) (.pack [(3,6,8)]))) (.alt (.pack [(3,6,7),(3,6,8),(3,4,7)]) (.cut 5 (.tie 4 5 2) (.pack [(0,3,6)])))) (.pack [(1,7,8),(2,3,7)]))))
theorem a0767 : certify 1589454 t0767 = true := by decide +kernel
#print axioms a0767
def t0768 : Ticket := .alt (.pack [(0,7,8),(3,6,8),(3,6,7),(1,6,8),(1,6,7),(6,7,8),(0,2,8),(0,1,8),(0,1,7),(2,4,7),(2,3,6),(3,7,8),(2,7,8),(0,2,7)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.cut 3 (.tie 1 3 2) (.alt (.pack [(1,6,7),(2,4,7),(1,6,8)]) (.cut 7 (.tie 1 7 2) (.pack [(1,6,8)]))))) (.pack [(0,7,8),(6,7,8)])) (.pack [(3,6,7),(3,6,8),(2,3,6),(3,7,8)]))
theorem a0768 : certify 1589486 t0768 = true := by decide +kernel
#print axioms a0768
def t0769 : Ticket := .alt (.pack [(2,7,8),(0,6,7),(0,6,8),(0,1,6),(0,2,8),(0,1,5),(1,7,8),(6,7,8),(0,7,8),(0,1,7),(0,1,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.alt (.tie 6 7 4) (.tie 6 7 5))) (.pack [(0,7,8)])) (.pack [(0,6,8)]))
theorem a0769 : certify 1590478 t0769 = true := by decide +kernel
#print axioms a0769
def t0770 : Ticket := .pack [(6,7,8),(0,7,8),(0,6,7),(0,1,7),(2,3,6)]
theorem a0770 : certify 1590510 t0770 = true := by decide +kernel
#print axioms a0770
end Formal384b.Q13NineWord
