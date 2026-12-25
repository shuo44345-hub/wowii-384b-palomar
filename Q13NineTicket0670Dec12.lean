module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0670 : Ticket := .pack [(6,7,8),(0,7,8),(0,2,6),(1,6,8)]
theorem a0670 : certify 1720429 t0670 = true := by decide +kernel
#print axioms a0670
def t0671 : Ticket := .pack [(1,7,8),(6,7,8),(4,6,7)]
theorem a0671 : certify 1721421 t0671 = true := by decide +kernel
#print axioms a0671
def t0672 : Ticket := .pack [(6,7,8)]
theorem a0672 : certify 1721453 t0672 = true := by decide +kernel
#print axioms a0672
def t0673 : Ticket := .pack [(0,6,7),(2,7,8),(2,6,8),(2,6,7)]
theorem a0673 : certify 672847 t0673 = true := by decide +kernel
#print axioms a0673
def t0674 : Ticket := .pack [(0,6,7),(4,6,8),(6,7,8)]
theorem a0674 : certify 672879 t0674 = true := by decide +kernel
#print axioms a0674
def t0675 : Ticket := .pack [(0,6,7),(2,7,8),(2,6,8),(2,6,7)]
theorem a0675 : certify 1197135 t0675 = true := by decide +kernel
#print axioms a0675
def t0676 : Ticket := .pack [(0,6,7),(2,3,8)]
theorem a0676 : certify 1197167 t0676 = true := by decide +kernel
#print axioms a0676
def t0677 : Ticket := .alt (.pack [(2,6,8),(0,7,8),(1,6,8),(2,6,7),(0,2,6),(0,6,7),(1,6,7),(0,6,8),(0,5,8)]) (.cut 6 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 6 7 3)) (.alt (.pack [(2,6,8)]) (.cut 8 (.tie 6 8 3) (.pack [(2,6,7)])))) (.pack [(2,7,8)]))
theorem a0677 : certify 1704015 t0677 = true := by decide +kernel
#print axioms a0677
end Formal384b.Q13NineWord
