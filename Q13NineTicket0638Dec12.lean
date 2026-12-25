module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0638 : Ticket := .pack [(6,7,8),(0,1,8),(0,1,7),(4,6,8),(0,7,8),(4,6,7)]
theorem a0638 : certify 656492 t0638 = true := by decide +kernel
#print axioms a0638
def t0639 : Ticket := .alt (.pack [(6,7,8),(0,2,8),(0,1,8),(0,2,7),(0,6,7),(0,1,7),(4,6,8),(0,6,8),(4,7,8)]) (.cut 0 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 0 7 2)) (.alt (.pack [(0,6,8)]) (.cut 8 (.tie 0 8 2) (.pack [(0,6,7)])))) (.pack [(6,7,8)]))
theorem a0639 : certify 672844 t0639 = true := by decide +kernel
#print axioms a0639
def t0640 : Ticket := .pack [(6,7,8),(4,6,7)]
theorem a0640 : certify 672876 t0640 = true := by decide +kernel
#print axioms a0640
def t0641 : Ticket := .pack [(3,7,8)]
theorem a0641 : certify 1179724 t0641 = true := by decide +kernel
#print axioms a0641
def t0642 : Ticket := .pack [(6,7,8)]
theorem a0642 : certify 1179756 t0642 = true := by decide +kernel
#print axioms a0642
def t0643 : Ticket := .alt (.pack [(3,7,8),(6,7,8),(4,6,8),(0,2,6),(0,6,7),(0,6,8),(2,3,8),(1,3,7),(0,1,8),(4,6,7),(3,6,8),(0,1,5),(1,4,7),(1,3,8),(0,1,7),(1,4,8)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.tie 1 2 2)) (.alt (.pack [(4,6,8),(0,6,7),(3,6,8),(0,6,8),(4,6,7)]) (.cut 7 (.tie 1 7 2) (.pack [(0,6,8)]))))) (.alt (.pack [(3,7,8)]) (.cut 0 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 0 7 2)) (.alt (.pack [(0,6,8),(1,3,8)]) (.cut 8 (.tie 0 8 2) (.pack [(0,6,7)])))) (.pack [(6,7,8)]))))
theorem a0643 : certify 1180748 t0643 = true := by decide +kernel
#print axioms a0643
def t0644 : Ticket := .pack [(6,7,8)]
theorem a0644 : certify 1180780 t0644 = true := by decide +kernel
#print axioms a0644
def t0645 : Ticket := .alt (.pack [(6,7,8),(4,6,8),(0,6,7),(0,2,8),(0,6,8),(0,1,8),(0,2,7),(0,1,7),(0,2,6),(2,3,7),(4,7,8),(2,3,8),(1,3,7)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.tie 1 2 3)) (.pack [(0,2,5),(4,6,8),(2,3,7),(0,6,7)])) (.pack [(0,1,5),(4,6,8),(1,3,7),(0,6,7)]))
theorem a0645 : certify 1197132 t0645 = true := by decide +kernel
#print axioms a0645
end Formal384b.Q13NineWord
