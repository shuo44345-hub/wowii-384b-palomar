module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0771 : Ticket := .alt (.pack [(3,7,8),(6,7,8),(2,7,8),(0,1,6),(3,6,8),(3,6,7),(2,3,6),(2,6,8),(4,7,8),(0,3,8),(2,6,7),(3,4,7),(2,4,7),(1,6,8),(0,3,6)]) (.cut 1 (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.tie 1 4 2)) (.alt (.pack [(3,7,8),(2,7,8)]) (.cut 0 (.tie 0 1 2) (.pack [(3,6,8),(3,6,7)])))) (.pack [(4,7,8),(6,7,8),(0,7,8)]))
theorem a0771 : certify 1720526 t0771 = true := by decide +kernel
#print axioms a0771
def t0772 : Ticket := .alt (.pack [(6,7,8),(3,6,7),(1,6,7),(1,6,8),(0,3,8),(2,3,8),(0,3,7),(0,1,8)]) (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(3,7,8)])) (.pack [(0,1,8)]))
theorem a0772 : certify 1720558 t0772 = true := by decide +kernel
#print axioms a0772
def t0773 : Ticket := .pack [(0,6,7),(6,7,8),(3,6,7),(0,1,5),(0,3,6),(2,6,7)]
theorem a0773 : certify 1721550 t0773 = true := by decide +kernel
#print axioms a0773
def t0774 : Ticket := .pack [(6,7,8)]
theorem a0774 : certify 1721582 t0774 = true := by decide +kernel
#print axioms a0774
def t0775 : Ticket := .pack [(0,6,7),(1,7,8),(1,4,8),(1,4,7)]
theorem a0775 : certify 672975 t0775 = true := by decide +kernel
#print axioms a0775
def t0776 : Ticket := .pack [(0,6,7),(1,4,8)]
theorem a0776 : certify 673007 t0776 = true := by decide +kernel
#print axioms a0776
def t0777 : Ticket := .pack [(0,6,7),(1,7,8),(1,4,6),(0,1,5),(2,3,7),(0,6,8),(6,7,8),(0,7,8)]
theorem a0777 : certify 1197263 t0777 = true := by decide +kernel
#print axioms a0777
def t0778 : Ticket := .pack [(0,6,7),(2,3,8)]
theorem a0778 : certify 1197295 t0778 = true := by decide +kernel
#print axioms a0778
end Formal384b.Q13NineWord
