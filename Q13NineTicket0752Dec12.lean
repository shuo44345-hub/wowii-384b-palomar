module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0752 : Ticket := .pack [(2,7,8),(1,6,7),(0,6,7),(2,6,8),(0,1,6),(4,7,8),(3,7,8)]
theorem a0752 : certify 1720523 t0752 = true := by decide +kernel
#print axioms a0752
def t0753 : Ticket := .pack [(1,6,7),(6,7,8),(0,6,7),(0,3,8),(2,4,7),(2,3,6)]
theorem a0753 : certify 1720555 t0753 = true := by decide +kernel
#print axioms a0753
def t0754 : Ticket := .pack [(6,7,8)]
theorem a0754 : certify 1721579 t0754 = true := by decide +kernel
#print axioms a0754
def t0755 : Ticket := .alt (.pack [(3,6,8),(0,2,8),(1,4,8),(2,3,4),(6,7,8),(3,7,8),(0,7,8),(2,7,8),(0,1,6),(4,7,8),(1,7,8),(2,6,7),(0,3,7),(1,4,5),(3,4,7),(2,4,7),(1,6,7),(0,1,7)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.tie 1 4 2)) (.alt (.pack [(6,7,8),(0,7,8),(4,7,8)]) (.cut 7 (.tie 4 7 2) (.pack [(1,4,8)]))))) (.alt (.pack [(3,7,8),(2,7,8),(2,3,7)]) (.cut 7 (.cut 6 (.tie 6 7 2) (.pack [(0,3,7)])) (.pack [(1,4,8)]))))
theorem a0755 : certify 671950 t0755 = true := by decide +kernel
#print axioms a0755
def t0756 : Ticket := .alt (.pack [(6,7,8),(3,6,8),(3,6,7),(0,1,8),(1,6,7),(2,3,4),(1,6,8),(0,1,7),(0,7,8),(0,2,8),(2,3,8),(0,2,7)]) (.cut 7 (.cut 1 (.tie 1 7 2) (.pack [(6,7,8),(4,6,7)])) (.pack [(1,6,8),(0,1,8)]))
theorem a0756 : certify 671982 t0756 = true := by decide +kernel
#print axioms a0756
def t0757 : Ticket := .alt (.pack [(0,6,7),(3,6,7),(6,7,8),(3,6,8),(2,6,7),(2,3,8),(2,6,8),(2,3,7),(2,3,4),(0,6,8),(1,4,7)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 3) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.tie 4 7 2)) (.alt (.pack [(2,3,8),(2,3,7)]) (.cut 6 (.tie 6 7 2) (.pack [(4,7,8)]))))) (.pack [(3,6,8),(2,6,8)])) (.pack [(1,4,7),(3,6,7),(2,6,7),(0,6,7)]))
theorem a0757 : certify 672974 t0757 = true := by decide +kernel
#print axioms a0757
def t0758 : Ticket := .pack [(6,7,8),(0,1,7),(3,6,7),(2,3,8)]
theorem a0758 : certify 673006 t0758 = true := by decide +kernel
#print axioms a0758
def t0759 : Ticket := .alt (.pack [(3,7,8),(6,7,8),(2,7,8),(0,7,8),(1,7,8),(0,1,6),(0,6,7),(3,6,7),(2,6,7),(2,3,7),(0,3,7),(0,2,7),(4,6,8),(3,6,8),(2,6,8),(0,3,8),(0,2,8)]) (.cut 1 (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 1 6 2)) (.alt (.tie 1 6 3) (.cut 4 (.tie 4 6 2) (.pack [(3,6,8),(3,6,7),(2,6,8),(2,6,7),(2,3,7)])))) (.alt (.pack [(0,7,8)]) (.cut 0 (.tie 0 1 3) (.pack [(6,7,8)])))) (.pack [(0,6,7)]))
theorem a0759 : certify 1196238 t0759 = true := by decide +kernel
#print axioms a0759
end Formal384b.Q13NineWord
