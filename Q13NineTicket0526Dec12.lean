module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0526 : Ticket := .pack [(6,7,8)]
theorem a0526 : certify 672801 t0526 = true := by decide +kernel
#print axioms a0526
def t0527 : Ticket := .pack [(6,7,8)]
theorem a0527 : certify 1720321 t0527 = true := by decide +kernel
#print axioms a0527
def t0528 : Ticket := .pack [(6,7,8)]
theorem a0528 : certify 1720353 t0528 = true := by decide +kernel
#print axioms a0528
def t0529 : Ticket := .pack [(6,7,8)]
theorem a0529 : certify 1721377 t0529 = true := by decide +kernel
#print axioms a0529
def t0530 : Ticket := .alt (.pack [(1,2,7),(0,6,7),(2,6,8),(0,1,8),(2,5,6),(2,4,6),(2,3,6)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.cut 7 (.alt (.tie 7 8 2) (.tie 7 8 3)) (.pack [(2,6,8)]))) (.alt (.pack [(2,6,7)]) (.cut 7 (.cap 0 [(7,1,0)]) (.cut 6 (.cap 0 [(6,1,0)]) (.cut 5 (.cap 0 [(5,1,0)]) (.cut 4 (.cap 0 [(4,1,0)]) (.cut 3 (.cap 0 [(3,1,0)]) (.cut 2 (.cap 0 [(2,1,0)]) (.cut 1 (.cap 0 [(1,1,0)]) (.cut 0 (.cap 0 [(0,1,0)]) (.alt (.alt (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,0)]) (.alt (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,0),(5,0,2)]) (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,0),(4,0,2),(5,0,2)]))) (.alt (.alt (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,1)]) (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,1),(5,0,2)])) (.alt (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,1),(4,0,2),(5,0,2)]) (.cap 5 [(0,0,2),(1,0,2),(2,0,2),(3,0,2),(4,0,2),(5,0,2)]))))))))))))))
theorem a0530 : certify 17411 t0530 = true := by decide +kernel
#print axioms a0530
def t0531 : Ticket := .alt (.pack [(1,2,8),(6,7,8),(1,2,7),(2,6,7)]) (.cut 6 (.cut 0 (.tie 0 6 2) (.pack [(6,7,8)])) (.pack [(0,7,8)]))
theorem a0531 : certify 17443 t0531 = true := by decide +kernel
#print axioms a0531
def t0532 : Ticket := .pack [(1,7,8)]
theorem a0532 : certify 132099 t0532 = true := by decide +kernel
#print axioms a0532
def t0533 : Ticket := .pack [(6,7,8)]
theorem a0533 : certify 132131 t0533 = true := by decide +kernel
#print axioms a0533
end Formal384b.Q13NineWord
