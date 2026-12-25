module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0614 : Ticket := .pack [(0,6,7),(2,3,8),(2,3,7),(6,7,8),(2,6,8),(2,7,8),(2,6,7)]
theorem a0614 : certify 148583 t0614 = true := by decide +kernel
#print axioms a0614
def t0615 : Ticket := .alt (.pack [(2,7,8),(1,7,8),(0,6,7),(0,5,6)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(2,6,8)])) (.pack [(2,6,7)]))
theorem a0615 : certify 541767 t0615 = true := by decide +kernel
#print axioms a0615
def t0616 : Ticket := .pack [(0,6,7),(6,7,8),(2,6,8),(2,6,7),(1,6,8),(2,7,8)]
theorem a0616 : certify 541799 t0616 = true := by decide +kernel
#print axioms a0616
def t0617 : Ticket := .alt (.pack [(0,7,8),(0,4,8),(2,6,8),(1,3,8),(0,6,7),(2,3,7),(2,3,8),(0,6,8),(0,4,7),(2,6,7),(1,3,7),(1,6,8),(1,6,7)]) (.cut 6 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 6 7 2) (.cut 8 (.tie 6 8 2) (.pack [(2,6,7)])))) (.alt (.pack [(2,6,8)]) (.cut 8 (.tie 6 8 2) (.pack [(2,6,7)])))) (.pack [(2,7,8)]))
theorem a0617 : certify 655431 t0617 = true := by decide +kernel
#print axioms a0617
def t0618 : Ticket := .pack [(0,7,8)]
theorem a0618 : certify 655463 t0618 = true := by decide +kernel
#print axioms a0618
def t0619 : Ticket := .pack [(1,7,8),(0,7,8),(0,6,7),(0,6,8),(0,4,8),(3,7,8),(1,6,8),(2,3,8)]
theorem a0619 : certify 656455 t0619 = true := by decide +kernel
#print axioms a0619
def t0620 : Ticket := .pack [(0,7,8),(2,6,8),(0,1,7),(2,6,7),(0,1,8)]
theorem a0620 : certify 656487 t0620 = true := by decide +kernel
#print axioms a0620
def t0621 : Ticket := .pack [(0,6,7),(2,7,8),(0,5,6),(0,2,8)]
theorem a0621 : certify 672839 t0621 = true := by decide +kernel
#print axioms a0621
end Formal384b.Q13NineWord
