module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0534 : Ticket := .pack [(0,6,7),(2,7,8),(1,7,8),(0,3,8)]
theorem a0534 : certify 148483 t0534 = true := by decide +kernel
#print axioms a0534
def t0535 : Ticket := .pack [(6,7,8),(2,6,7),(1,6,7)]
theorem a0535 : certify 148515 t0535 = true := by decide +kernel
#print axioms a0535
def t0536 : Ticket := .alt (.pack [(0,6,7),(0,6,8),(2,4,8),(1,3,8),(1,2,6),(0,3,4),(0,5,6),(6,7,8),(2,7,8),(2,4,7),(1,3,7)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.tie 6 8 2)) (.alt (.pack [(2,7,8)]) (.cut 0 (.tie 0 8 2) (.pack [(6,7,8)]))))) (.alt (.pack [(0,6,7)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.tie 6 7 2)) (.alt (.pack [(2,7,8)]) (.cut 0 (.tie 0 7 2) (.pack [(6,7,8)]))))) (.alt (.pack [(0,6,8)]) (.cut 6 (.cap 0 [(6,1,0)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 3 (.cap 0 [(3,1,0)]) (.cut 2 (.cap 0 [(2,1,0)]) (.cut 1 (.cap 0 [(1,1,0)]) (.cut 0 (.cap 0 [(0,1,0)]) (.alt (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,0)]) (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,1)])))))))))))))
theorem a0536 : certify 655363 t0536 = true := by decide +kernel
#print axioms a0536
def t0537 : Ticket := .pack [(6,7,8)]
theorem a0537 : certify 655395 t0537 = true := by decide +kernel
#print axioms a0537
def t0538 : Ticket := .pack [(1,7,8)]
theorem a0538 : certify 656387 t0538 = true := by decide +kernel
#print axioms a0538
def t0539 : Ticket := .pack [(6,7,8)]
theorem a0539 : certify 656419 t0539 = true := by decide +kernel
#print axioms a0539
def t0540 : Ticket := .pack [(2,7,8),(0,6,7),(2,6,7)]
theorem a0540 : certify 672771 t0540 = true := by decide +kernel
#print axioms a0540
def t0541 : Ticket := .pack [(6,7,8),(2,6,8)]
theorem a0541 : certify 672803 t0541 = true := by decide +kernel
#print axioms a0541
end Formal384b.Q13NineWord
