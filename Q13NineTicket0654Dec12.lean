module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0654 : Ticket := .pack [(6,7,8),(1,6,8),(1,6,7),(4,6,8),(0,7,8)]
theorem a0654 : certify 656493 t0654 = true := by decide +kernel
#print axioms a0654
def t0655 : Ticket := .alt (.pack [(1,6,8),(0,2,8),(0,6,8),(1,6,7),(0,2,7),(0,6,7),(0,5,6),(2,3,4),(6,7,8),(0,7,8),(4,7,8),(2,4,8),(1,4,6),(1,3,6)]) (.cut 6 (.cut 0 (.alt (.tie 0 6 2) (.tie 0 6 3)) (.pack [(2,7,8)])) (.pack [(1,7,8)]))
theorem a0655 : certify 671821 t0655 = true := by decide +kernel
#print axioms a0655
def t0656 : Ticket := .pack [(1,6,8),(0,7,8),(0,2,7),(6,7,8),(4,6,8)]
theorem a0656 : certify 671853 t0656 = true := by decide +kernel
#print axioms a0656
def t0657 : Ticket := .pack [(0,2,8),(1,7,8),(6,7,8),(0,6,7),(1,6,7),(1,6,8)]
theorem a0657 : certify 672845 t0657 = true := by decide +kernel
#print axioms a0657
def t0658 : Ticket := .pack [(6,7,8),(1,6,7),(2,6,7)]
theorem a0658 : certify 672877 t0658 = true := by decide +kernel
#print axioms a0658
def t0659 : Ticket := .alt (.pack [(1,7,8),(6,7,8),(0,7,8),(3,7,8),(0,6,7),(4,6,8),(1,6,7),(0,1,7),(1,3,7)]) (.cut 6 (.cut 2 (.alt (.tie 2 6 2) (.cut 3 (.tie 2 3 2) (.pack [(1,7,8)]))) (.pack [(4,6,8)])) (.pack [(0,7,8)]))
theorem a0659 : certify 1180749 t0659 = true := by decide +kernel
#print axioms a0659
def t0660 : Ticket := .pack [(6,7,8),(0,7,8),(1,3,8),(1,6,7),(1,6,8)]
theorem a0660 : certify 1180781 t0660 = true := by decide +kernel
#print axioms a0660
def t0661 : Ticket := .alt (.pack [(0,6,7),(0,6,8),(3,7,8),(1,4,6),(0,2,7),(1,6,7),(0,2,8),(1,6,8),(0,1,6),(0,7,8),(0,3,6),(2,7,8),(0,2,6),(1,7,8),(0,2,5),(6,7,8),(2,3,8)]) (.cut 2 (.cut 7 (.alt (.alt (.cap 0 [(7,1,0)]) (.tie 2 7 2)) (.alt (.tie 2 7 3) (.cut 1 (.alt (.alt (.tie 1 2 2) (.tie 1 7 2)) (.alt (.tie 1 7 3) (.cut 6 (.alt (.tie 1 6 3) (.tie 2 6 3)) (.pack [(1,7,8)])))) (.pack [(4,6,8),(3,7,8)])))) (.alt (.pack [(0,6,8)]) (.cut 3 (.tie 2 3 2) (.pack [(1,4,6)])))) (.pack [(0,5,8),(3,7,8)]))
theorem a0661 : certify 1196109 t0661 = true := by decide +kernel
#print axioms a0661
end Formal384b.Q13NineWord
