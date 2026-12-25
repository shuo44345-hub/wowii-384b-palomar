module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0360 : Ticket := .alt (.pack [(1,3,5),(0,2,4),(6,7,8),(3,4,5),(1,2,6),(0,3,6),(0,3,8),(1,2,8),(3,7,8),(2,7,8)]) (.cut 8 (.cut 7 (.cut 1 (.alt (.tie 1 7 3) (.alt (.tie 1 7 4) (.cut 4 (.tie 1 4 2) (.pack [(1,2,8)])))) (.alt (.pack [(3,5,7),(3,5,8)]) (.cut 4 (.tie 4 7 3) (.pack [(5,6,7)])))) (.pack [(1,3,5),(0,2,4)])) (.pack [(1,3,5),(0,2,4)]))
theorem a0360 : certify 1763601 t0360 = true := by decide +kernel
#print axioms a0360
def t0361 : Ticket := .alt (.pack [(6,7,8),(2,5,6),(2,6,7),(0,2,3),(2,5,8),(2,6,8),(5,7,8),(2,3,6)]) (.cut 5 (.cut 0 (.alt (.tie 0 5 2) (.alt (.tie 0 5 4) (.cut 4 (.alt (.tie 0 4 3) (.tie 4 5 5)) (.pack [(1,5,7)])))) (.pack [(2,3,6),(2,3,8)])) (.pack [(4,6,7)]))
theorem a0361 : certify 1807472 t0361 = true := by decide +kernel
#print axioms a0361
def t0362 : Ticket := .alt (.pack [(6,7,8),(2,6,7),(5,6,7),(2,6,8),(5,7,8)]) (.cut 1 (.cut 0 (.alt (.tie 0 1 2) (.alt (.tie 0 1 3) (.cut 3 (.alt (.tie 0 3 4) (.tie 1 3 4)) (.pack [(2,6,8)])))) (.pack [(1,4,5)])) (.pack [(0,4,5)]))
theorem a0362 : certify 1815585 t0362 = true := by decide +kernel
#print axioms a0362
def t0363 : Ticket := .alt (.pack [(3,6,8),(2,5,8),(4,6,7),(3,5,7),(2,6,7),(6,7,8),(4,6,8),(3,6,7),(2,5,7),(2,6,8),(3,5,8),(5,7,8),(4,7,8),(4,5,8),(3,5,6),(3,4,6),(2,5,6)]) (.cut 3 (.cut 2 (.alt (.alt (.tie 2 3 2) (.tie 2 3 3)) (.alt (.tie 2 3 4) (.cut 1 (.alt (.tie 1 2 3) (.alt (.tie 1 3 3) (.cut 0 (.alt (.tie 0 1 3) (.alt (.tie 0 2 3) (.tie 0 3 3))) (.pack [(4,6,8),(4,6,7),(1,4,8),(1,4,7)])))) (.pack [(4,6,8),(0,4,8),(4,6,7),(0,4,7)])))) (.alt (.pack [(3,5,6)]) (.cut 8 (.cut 7 (.tie 7 8 5) (.pack [(4,6,8)])) (.pack [(4,6,7)])))) (.alt (.pack [(2,5,6)]) (.cut 8 (.cut 7 (.tie 7 8 5) (.pack [(4,6,8)])) (.pack [(4,6,7)]))))
theorem a0363 : certify 1875504 t0363 = true := by decide +kernel
#print axioms a0363
def t0364 : Ticket := .alt (.pack [(6,7,8),(4,5,8),(4,5,7),(3,6,8),(2,6,8),(3,6,7),(2,6,7),(5,7,8),(4,7,8),(1,3,5),(5,6,7),(4,6,7),(0,2,4)]) (.cut 1 (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 1 2 2)) (.alt (.tie 1 2 3) (.cut 3 (.alt (.alt (.tie 1 3 2) (.tie 1 3 3)) (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.cut 0 (.alt (.alt (.tie 0 1 3) (.tie 0 2 2)) (.alt (.tie 0 2 3) (.alt (.tie 0 3 2) (.tie 0 3 3)))) (.pack [(2,4,6)]))))) (.pack [(5,6,8),(1,5,8),(5,6,7),(1,5,7),(2,6,7),(2,6,8)])))) (.alt (.pack [(0,4,8),(4,6,8),(6,7,8),(0,4,7),(4,6,7),(3,6,8),(3,6,7)]) (.cut 3 (.alt (.tie 1 3 3) (.cut 0 (.tie 0 3 2) (.pack [(4,7,8)]))) (.pack [(4,5,6)])))) (.pack [(3,5,6),(0,2,4)]))
theorem a0364 : certify 1879344 t0364 = true := by decide +kernel
#print axioms a0364
def t0365 : Ticket := .pack [(6,7,8),(3,5,8),(3,6,7),(4,6,7),(3,5,6),(4,5,8),(3,6,8),(4,5,7),(3,4,6)]
theorem a0365 : certify 1887792 t0365 = true := by decide +kernel
#print axioms a0365
def t0366 : Ticket := .alt (.pack [(6,7,8),(5,6,7),(3,6,7),(3,6,8),(5,7,8),(4,5,8),(3,4,6)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 2) (.cut 1 (.alt (.tie 1 2 3) (.tie 1 3 2)) (.pack [(5,7,8)]))) (.pack [(1,5,7)])) (.pack [(6,7,8)]))
theorem a0366 : certify 1920304 t0366 = true := by decide +kernel
#print axioms a0366
def t0367 : Ticket := .pack [(6,7,8),(3,6,7),(3,6,8),(5,6,7),(2,5,8),(2,5,7),(1,5,7),(2,3,6)]
theorem a0367 : certify 1950832 t0367 = true := by decide +kernel
#print axioms a0367
end Formal384b.Q13NineWord
