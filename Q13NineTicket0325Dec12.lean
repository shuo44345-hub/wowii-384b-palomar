module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0325 : Ticket := .alt (.pack [(0,4,5),(5,6,7),(3,4,8),(5,6,8),(3,4,7),(6,7,8),(2,7,8),(3,6,7),(1,3,6),(0,1,2),(4,5,6),(2,6,7)]) (.cut 0 (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 0 5 2)) (.alt (.tie 0 5 3) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 0 1 2) (.tie 0 1 3))) (.alt (.tie 1 5 2) (.alt (.tie 1 5 3) (.cut 2 (.tie 2 5 2) (.pack [(3,7,8)]))))) (.alt (.pack [(2,3,8),(3,6,7),(0,2,7),(3,6,8),(2,6,8),(2,6,7),(0,2,8)]) (.cut 4 (.alt (.tie 0 4 3) (.tie 4 5 2)) (.pack [(3,5,6),(2,3,8)])))))) (.alt (.pack [(6,7,8),(1,6,8),(3,4,8)]) (.cut 2 (.alt (.tie 0 2 2) (.cut 1 (.alt (.tie 0 1 2) (.alt (.tie 0 1 3) (.tie 1 2 2))) (.pack [(3,4,6)]))) (.pack [(1,3,6)])))) (.pack [(1,2,3)]))
theorem a0325 : certify 750372 t0325 = true := by decide +kernel
#print axioms a0325
def t0326 : Ticket := .pack [(4,5,6),(3,6,7),(5,6,7),(2,4,5),(6,7,8),(5,6,8),(4,5,8),(3,5,6)]
theorem a0326 : certify 775728 t0326 = true := by decide +kernel
#print axioms a0326
def t0327 : Ticket := .alt (.pack [(0,4,5),(1,2,3),(6,7,8),(1,4,8),(0,2,3),(5,6,8),(1,6,8),(1,6,7),(5,6,7),(3,7,8),(2,7,8),(1,3,6),(1,2,6)]) (.cut 0 (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 0 5 2)) (.alt (.tie 0 5 3) (.cut 4 (.alt (.tie 0 4 2) (.alt (.tie 4 5 2) (.cut 1 (.alt (.tie 0 1 2) (.alt (.tie 0 1 4) (.tie 1 5 3))) (.pack [(0,2,3)])))) (.pack [(1,5,6),(5,6,7)])))) (.alt (.pack [(1,4,6),(4,7,8),(0,4,7),(1,4,8),(0,4,8)]) (.cut 4 (.alt (.tie 0 4 2) (.cut 6 (.tie 4 6 2) (.pack [(1,4,8)]))) (.pack [(1,6,7)])))) (.pack [(1,2,3),(4,7,8)]))
theorem a0327 : certify 782881 t0327 = true := by decide +kernel
#print axioms a0327
def t0328 : Ticket := .pack [(4,5,6),(4,7,8)]
theorem a0328 : certify 906800 t0328 = true := by decide +kernel
#print axioms a0328
def t0329 : Ticket := .pack [(3,5,8),(4,5,6)]
theorem a0329 : certify 976432 t0329 = true := by decide +kernel
#print axioms a0329
def t0330 : Ticket := .alt (.pack [(2,5,6),(4,7,8),(4,6,8),(1,7,8),(0,7,8),(4,6,7),(4,5,7),(3,4,6),(0,1,2),(1,4,7),(1,3,7),(0,4,7),(0,3,7)]) (.cut 7 (.cut 2 (.alt (.tie 2 7 2) (.cut 6 (.alt (.tie 2 6 2) (.cut 5 (.alt (.tie 5 6 3) (.tie 5 6 4)) (.pack [(2,6,8)]))) (.pack [(2,5,8)]))) (.pack [(5,6,7)])) (.pack [(2,5,6)]))
theorem a0330 : certify 990768 t0330 = true := by decide +kernel
#print axioms a0330
def t0331 : Ticket := .alt (.pack [(5,6,7),(5,6,8),(2,6,8),(1,5,8),(2,4,6),(4,7,8),(3,7,8),(2,6,7),(1,5,7),(6,7,8),(5,7,8)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.cut 0 (.alt (.tie 0 1 2) (.alt (.tie 0 2 2) (.cut 6 (.alt (.tie 0 6 4) (.cut 5 (.tie 0 5 4) (.pack [(2,6,8),(2,6,7)]))) (.alt (.pack [(1,5,8),(1,5,7)]) (.cut 5 (.tie 0 5 4) (.pack [(2,6,8),(2,6,7)])))))) (.pack [(2,4,6),(1,3,5)])))) (.pack [(3,5,6),(2,5,6)])) (.pack [(4,5,6),(1,5,6)]))
theorem a0331 : certify 994608 t0331 = true := by decide +kernel
#print axioms a0331
def t0332 : Ticket := .pack [(6,7,8),(5,6,7),(1,2,5),(5,6,8),(4,7,8),(3,6,7),(4,6,7)]
theorem a0332 : certify 1002800 t0332 = true := by decide +kernel
#print axioms a0332
end Formal384b.Q13NineWord
