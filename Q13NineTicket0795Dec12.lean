module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0795 : Ticket := .pack [(0,3,6),(1,7,8)]
theorem a0795 : certify 1590491 t0795 = true := by decide +kernel
#print axioms a0795
def t0796 : Ticket := .pack [(6,7,8),(1,6,7)]
theorem a0796 : certify 1590523 t0796 = true := by decide +kernel
#print axioms a0796
def t0797 : Ticket := .pack [(4,6,8),(2,3,4),(6,7,8),(4,7,8),(1,7,8),(0,7,8),(1,4,8),(0,4,8),(4,6,7),(3,6,8),(2,6,8),(1,3,8),(1,2,8),(0,3,8),(0,2,8)]
theorem a0797 : certify 672206 t0797 = true := by decide +kernel
#print axioms a0797
def t0798 : Ticket := .alt (.pack [(1,6,8),(0,4,8),(0,7,8),(0,4,7),(1,6,7),(0,3,7),(2,6,7),(0,1,7),(6,7,8),(3,6,8),(4,6,7),(3,6,7),(2,3,4),(0,2,7)]) (.cut 8 (.cut 6 (.tie 6 8 3) (.pack [(0,7,8)])) (.pack [(4,6,7),(3,6,7),(2,6,7)]))
theorem a0798 : certify 672238 t0798 = true := by decide +kernel
#print axioms a0798
def t0799 : Ticket := .pack [(0,1,5),(0,1,8)]
theorem a0799 : certify 673262 t0799 = true := by decide +kernel
#print axioms a0799
def t0800 : Ticket := .alt (.pack [(4,6,8),(0,1,6),(3,7,8),(1,7,8),(2,7,8),(0,1,5),(4,6,7),(0,7,8),(4,7,8),(1,3,8),(0,3,8),(6,7,8),(1,6,7),(0,6,7),(4,5,6),(1,6,8),(0,6,8),(3,4,7),(2,4,7)]) (.cut 6 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 5 6 2) (.cut 1 (.alt (.tie 1 5 2) (.alt (.tie 1 6 3) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 4)) (.alt (.tie 0 1 5) (.alt (.tie 0 5 2) (.tie 0 6 3)))) (.pack [(1,6,8),(1,6,7)])))) (.pack [(0,6,8),(0,6,7),(0,5,8)])))) (.alt (.pack [(0,1,6),(1,3,8),(0,3,8)]) (.cut 7 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.cut 1 (.alt (.tie 1 6 2) (.alt (.tie 1 7 5) (.cut 4 (.tie 4 6 2) (.pack [(3,7,8)])))) (.pack [(0,5,8),(0,6,7),(0,6,8)])))) (.alt (.pack [(0,1,6)]) (.cut 1 (.tie 1 6 2) (.pack [(4,6,8),(0,6,8)])))))) (.pack [(0,1,5),(4,7,8)]))
theorem a0800 : certify 1196494 t0800 = true := by decide +kernel
#print axioms a0800
def t0801 : Ticket := .alt (.pack [(0,1,5),(1,4,6),(4,6,8),(4,6,7),(1,6,8),(3,7,8),(2,7,8),(6,7,8),(3,6,7),(2,6,7)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.cut 8 (.tie 1 8 3) (.pack [(4,6,7)]))) (.pack [(0,7,8),(6,7,8)])) (.pack [(3,6,7),(2,6,7),(3,6,8),(2,6,8),(2,3,8)]))
theorem a0801 : certify 1196526 t0801 = true := by decide +kernel
#print axioms a0801
def t0802 : Ticket := .pack [(0,1,5),(4,6,8),(6,7,8)]
theorem a0802 : certify 1197550 t0802 = true := by decide +kernel
#print axioms a0802
end Formal384b.Q13NineWord
