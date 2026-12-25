module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0622 : Ticket := .pack [(6,7,8),(2,6,7),(1,6,7)]
theorem a0622 : certify 672871 t0622 = true := by decide +kernel
#print axioms a0622
def t0623 : Ticket := .alt (.pack [(2,7,8),(0,6,7),(0,5,8),(2,6,8),(0,4,8),(1,6,8),(0,6,8),(2,6,7),(1,6,7),(0,5,7),(0,4,7),(2,3,6),(1,3,6),(0,2,6),(0,1,6),(6,7,8)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 6 7 2) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 6 2)) (.alt (.tie 2 7 3) (.alt (.tie 2 7 4) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.tie 5 6 2)) (.alt (.pack [(0,4,8)]) (.cut 8 (.tie 6 8 2) (.pack [(2,6,7)]))))))) (.alt (.pack [(0,6,7),(0,6,8),(1,6,7),(1,3,6)]) (.cut 1 (.alt (.tie 1 6 2) (.alt (.tie 1 7 3) (.cut 5 (.tie 5 6 2) (.pack [(0,4,8)])))) (.pack [(0,6,7),(3,6,7)])))))) (.alt (.pack [(0,6,8)]) (.cut 2 (.alt (.tie 2 6 2) (.cut 8 (.tie 6 8 2) (.pack [(0,6,7)]))) (.alt (.pack [(1,3,6),(0,6,8),(0,6,7),(1,6,8)]) (.cut 8 (.tie 6 8 2) (.pack [(2,6,7)]))))))) (.alt (.pack [(2,7,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.tie 2 3 2) (.cut 1 (.alt (.tie 1 2 2) (.cut 8 (.alt (.tie 3 8 2) (.cut 7 (.tie 3 7 2) (.pack [(0,6,8)]))) (.alt (.pack [(0,6,7)]) (.cut 7 (.tie 3 7 2) (.pack [(0,6,8)]))))) (.alt (.pack [(0,6,8),(0,6,7),(6,7,8)]) (.cut 8 (.alt (.tie 3 8 2) (.cut 7 (.tie 3 7 2) (.pack [(2,3,6)]))) (.alt (.pack [(2,3,6)]) (.cut 7 (.tie 3 7 2) (.pack [(2,3,6)]))))))) (.alt (.pack [(0,5,8),(0,6,7),(0,5,7),(0,4,8),(6,7,8),(0,4,7)]) (.cut 8 (.alt (.tie 3 8 2) (.cut 7 (.tie 3 7 2) (.pack [(1,3,6)]))) (.alt (.pack [(1,3,6)]) (.cut 7 (.tie 3 7 2) (.pack [(1,3,6)]))))))) (.alt (.pack [(2,6,8),(2,6,7),(2,5,8),(2,5,7),(2,4,8),(2,4,7),(1,6,8),(1,6,7),(0,2,6),(0,1,6)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.tie 1 2 3)) (.pack [(2,3,6)])) (.pack [(1,3,6)]))))))
theorem a0623 : certify 1572935 t0623 = true := by decide +kernel
#print axioms a0623
def t0624 : Ticket := .pack [(0,7,8)]
theorem a0624 : certify 1572967 t0624 = true := by decide +kernel
#print axioms a0624
def t0625 : Ticket := .pack [(1,7,8)]
theorem a0625 : certify 1573959 t0625 = true := by decide +kernel
#print axioms a0625
def t0626 : Ticket := .pack [(0,7,8),(1,7,8),(2,6,7)]
theorem a0626 : certify 1573991 t0626 = true := by decide +kernel
#print axioms a0626
def t0627 : Ticket := .pack [(2,7,8),(1,7,8),(0,6,8)]
theorem a0627 : certify 1590343 t0627 = true := by decide +kernel
#print axioms a0627
def t0628 : Ticket := .pack [(6,7,8),(0,6,7),(3,6,8)]
theorem a0628 : certify 1590375 t0628 = true := by decide +kernel
#print axioms a0628
def t0629 : Ticket := .alt (.pack [(2,6,8),(2,6,7),(1,6,8),(0,6,8),(0,2,6),(1,6,7),(0,6,7),(0,5,8),(2,7,8),(0,4,8),(2,3,8),(1,3,6),(2,3,7),(0,5,7),(1,3,8),(0,4,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 7 (.alt (.alt (.cap 0 [(7,1,0)]) (.tie 6 7 2)) (.alt (.tie 6 7 3) (.cut 8 (.tie 6 8 3) (.pack [(2,6,7)])))) (.alt (.pack [(2,6,8)]) (.cut 8 (.tie 6 8 3) (.pack [(2,6,7)]))))) (.alt (.pack [(2,7,8)]) (.cut 2 (.cut 1 (.tie 1 2 3) (.pack [(2,3,7)])) (.pack [(1,3,7)]))))
theorem a0629 : certify 1704007 t0629 = true := by decide +kernel
#print axioms a0629
end Formal384b.Q13NineWord
