module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0348 : Ticket := .alt (.pack [(4,6,8),(4,6,7),(2,5,6),(0,2,3),(1,5,7),(5,7,8),(2,6,7),(2,4,6),(2,5,8),(2,6,8),(2,5,7),(6,7,8),(1,5,8),(3,7,8)]) (.cut 3 (.cut 0 (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 1 (.alt (.tie 0 1 2) (.alt (.tie 1 3 3) (.cut 7 (.alt (.tie 0 7 3) (.tie 1 7 2)) (.pack [(2,5,8)])))) (.alt (.pack [(0,2,3)]) (.cut 2 (.tie 0 2 2) (.pack [(5,6,7)])))))) (.pack [(1,4,5),(2,4,6)])) (.pack [(0,1,4)]))
theorem a0348 : certify 1545328 t0348 = true := by decide +kernel
#print axioms a0348
def t0349 : Ticket := .pack [(2,4,6),(5,7,8),(5,6,7)]
theorem a0349 : certify 1549416 t0349 = true := by decide +kernel
#print axioms a0349
def t0350 : Ticket := .alt (.pack [(4,6,7),(4,6,8),(2,6,7),(2,6,8),(6,7,8),(1,5,7),(0,5,7),(1,5,8),(0,4,8),(0,5,8),(1,4,8),(5,7,8),(1,4,7),(0,4,7),(5,6,7),(4,7,8),(1,4,6),(1,2,3),(0,2,3)]) (.cut 1 (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 1 4) (.cut 2 (.alt (.tie 0 2 3) (.tie 1 2 3)) (.alt (.pack [(1,4,6),(0,4,6)]) (.cut 6 (.alt (.tie 0 6 2) (.tie 1 6 2)) (.pack [(1,4,8),(0,4,8)])))))) (.pack [(1,2,3),(1,4,5)])) (.pack [(0,2,3),(0,4,5)]))
theorem a0350 : certify 1553441 t0350 = true := by decide +kernel
#print axioms a0350
def t0351 : Ticket := .pack [(6,7,8),(4,5,6),(3,6,7),(3,4,6)]
theorem a0351 : certify 1693232 t0351 = true := by decide +kernel
#print axioms a0351
def t0352 : Ticket := .alt (.pack [(3,4,5),(6,7,8),(2,5,7),(3,4,7),(2,5,8)]) (.cut 8 (.cut 6 (.cut 2 (.alt (.tie 2 6 4) (.cut 1 (.alt (.tie 1 2 2) (.tie 1 6 3)) (.alt (.pack [(4,6,7)]) (.cut 5 (.tie 2 5 2) (.pack [(4,6,8)]))))) (.pack [(0,1,6)])) (.pack [(0,1,2)])) (.pack [(3,4,5)]))
theorem a0352 : certify 1727128 t0352 = true := by decide +kernel
#print axioms a0352
def t0353 : Ticket := .alt (.pack [(2,5,6),(4,5,7),(2,6,7),(4,5,8),(3,5,7),(3,5,8),(2,6,8),(2,5,8),(5,7,8),(3,4,5)]) (.cut 8 (.cut 6 (.alt (.tie 6 8 3) (.cut 7 (.tie 6 7 3) (.pack [(2,5,6)]))) (.pack [(2,5,8),(2,5,7)])) (.pack [(2,6,7),(2,5,6)]))
theorem a0353 : certify 1744432 t0353 = true := by decide +kernel
#print axioms a0353
def t0354 : Ticket := .alt (.pack [(6,7,8),(2,6,7),(4,5,7),(2,6,8),(4,5,8),(5,6,7),(4,7,8),(3,5,6)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.cut 0 (.alt (.tie 0 2 2) (.cut 7 (.tie 0 7 4) (.pack [(2,6,8)]))) (.pack [(1,3,5)]))) (.pack [(3,5,6)])) (.pack [(6,7,8)]))
theorem a0354 : certify 1748272 t0354 = true := by decide +kernel
#print axioms a0354
def t0355 : Ticket := .pack [(6,7,8)]
theorem a0355 : certify 1758768 t0355 = true := by decide +kernel
#print axioms a0355
end Formal384b.Q13NineWord
