module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0678 : Ticket := .pack [(0,7,8),(0,5,7)]
theorem a0678 : certify 1704047 t0678 = true := by decide +kernel
#print axioms a0678
def t0679 : Ticket := .pack [(2,6,8),(1,7,8),(0,6,8),(0,6,7),(2,6,7)]
theorem a0679 : certify 1705039 t0679 = true := by decide +kernel
#print axioms a0679
def t0680 : Ticket := .pack [(0,7,8),(2,6,8)]
theorem a0680 : certify 1705071 t0680 = true := by decide +kernel
#print axioms a0680
def t0681 : Ticket := .pack [(0,6,7),(2,7,8)]
theorem a0681 : certify 1721423 t0681 = true := by decide +kernel
#print axioms a0681
def t0682 : Ticket := .pack [(6,7,8)]
theorem a0682 : certify 1721455 t0682 = true := by decide +kernel
#print axioms a0682
def t0683 : Ticket := .alt (.pack [(5,7,8),(6,7,8),(0,7,8),(4,7,8),(3,7,8),(0,6,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 0 (.alt (.tie 0 6 2) (.tie 0 6 3)) (.pack [(6,7,8)]))) (.alt (.pack [(0,7,8)]) (.cut 2 (.cut 1 (.tie 1 2 3) (.pack [(2,5,6),(2,4,6),(2,3,6)])) (.pack [(1,5,6),(1,4,6),(1,3,6)]))))
theorem a0683 : certify 1704028 t0683 = true := by decide +kernel
#print axioms a0683
def t0684 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(2,5,6),(5,6,8)]) (.cut 6 (.cut 0 (.tie 0 6 3) (.pack [(6,7,8)])) (.pack [(0,7,8)]))
theorem a0684 : certify 1704060 t0684 = true := by decide +kernel
#print axioms a0684
def t0685 : Ticket := .alt (.pack [(0,1,8),(0,2,6),(5,7,8),(0,6,7),(6,7,8),(1,5,7),(2,5,8),(2,4,6),(2,3,6)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.alt (.tie 6 7 4) (.cut 0 (.tie 0 7 3) (.pack [(6,7,8)])))) (.alt (.pack [(0,2,8)]) (.cut 0 (.tie 0 7 3) (.pack [(6,7,8)])))) (.pack [(0,2,6)]))
theorem a0685 : certify 1705052 t0685 = true := by decide +kernel
#print axioms a0685
end Formal384b.Q13NineWord
