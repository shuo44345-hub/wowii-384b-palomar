module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0646 : Ticket := .pack [(6,7,8)]
theorem a0646 : certify 1197164 t0646 = true := by decide +kernel
#print axioms a0646
def t0647 : Ticket := .alt (.pack [(4,7,8),(6,7,8),(3,7,8),(0,7,8),(0,6,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 4 (.alt (.tie 4 6 2) (.cut 3 (.tie 3 4 2) (.pack [(4,7,8)]))) (.pack [(3,7,8)]))) (.alt (.pack [(0,7,8)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.tie 1 2 3)) (.pack [(0,2,5)])) (.pack [(0,1,5)]))))
theorem a0647 : certify 1704012 t0647 = true := by decide +kernel
#print axioms a0647
def t0648 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(2,4,6),(4,6,8),(2,3,6),(1,4,6),(1,3,6)]) (.cut 6 (.cut 0 (.tie 0 6 2) (.pack [(6,7,8)])) (.pack [(0,7,8)]))
theorem a0648 : certify 1704044 t0648 = true := by decide +kernel
#print axioms a0648
def t0649 : Ticket := .alt (.pack [(6,7,8),(4,7,8),(0,2,6),(0,6,7),(0,6,8),(3,7,8),(1,4,7),(4,6,8),(1,3,7),(2,4,8)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.tie 1 2 2)) (.alt (.pack [(4,6,8),(0,6,7),(0,6,8)]) (.cut 7 (.tie 1 7 2) (.pack [(0,6,8)]))))) (.alt (.pack [(4,7,8),(3,7,8)]) (.cut 7 (.cut 0 (.tie 0 7 2) (.pack [(6,7,8)])) (.pack [(0,6,8)]))))
theorem a0649 : certify 1705036 t0649 = true := by decide +kernel
#print axioms a0649
def t0650 : Ticket := .pack [(6,7,8),(0,7,8),(0,1,8)]
theorem a0650 : certify 1705068 t0650 = true := by decide +kernel
#print axioms a0650
def t0651 : Ticket := .pack [(6,7,8),(0,6,7),(0,6,8),(0,2,6),(0,1,8),(2,4,8)]
theorem a0651 : certify 1721420 t0651 = true := by decide +kernel
#print axioms a0651
def t0652 : Ticket := .pack [(6,7,8)]
theorem a0652 : certify 1721452 t0652 = true := by decide +kernel
#print axioms a0652
def t0653 : Ticket := .alt (.pack [(1,7,8),(6,7,8),(1,6,8),(1,6,7),(0,6,7),(0,1,7),(4,6,8),(3,6,8),(1,4,7),(1,3,7)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.cut 2 (.alt (.tie 2 6 2) (.tie 2 7 2)) (.pack [(0,6,7)])))) (.pack [(0,7,8)])) (.pack [(1,6,8)]))
theorem a0653 : certify 656461 t0653 = true := by decide +kernel
#print axioms a0653
end Formal384b.Q13NineWord
