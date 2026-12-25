module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0368 : Ticket := .pack [(6,7,8)]
theorem a0368 : certify 1985840 t0368 = true := by decide +kernel
#print axioms a0368
def t0369 : Ticket := .alt (.pack [(6,7,8),(2,5,8),(1,6,8),(1,5,8),(2,6,8),(5,7,8),(2,6,7),(1,5,7),(2,4,6),(2,5,7),(1,6,7),(1,3,6),(0,2,4),(0,1,3),(4,7,8),(3,7,8),(0,3,4),(2,7,8)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 0 2 2)) (.alt (.tie 0 2 3) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 0 1 2) (.tie 0 1 3))) (.alt (.alt (.tie 1 2 2) (.tie 1 2 4)) (.alt (.tie 1 2 5) (.cut 4 (.alt (.alt (.tie 0 4 2) (.tie 2 4 2)) (.alt (.tie 2 4 4) (.cut 3 (.tie 1 3 2) (.pack [(4,7,8)])))) (.alt (.pack [(0,1,3)]) (.cut 3 (.tie 1 3 2) (.pack [(4,7,8)]))))))) (.alt (.pack [(2,5,6),(3,6,8),(3,6,7),(6,7,8),(2,5,8),(5,7,8),(3,5,8)]) (.cut 4 (.alt (.alt (.tie 0 4 2) (.tie 0 4 3)) (.alt (.tie 2 4 2) (.cut 7 (.alt (.tie 0 7 3) (.tie 2 7 2)) (.pack [(2,6,8)])))) (.pack [(0,1,3)])))))) (.alt (.pack [(6,7,8),(4,6,8),(1,5,6),(4,6,7),(1,5,8),(4,5,8),(5,7,8),(4,5,7),(1,6,8)]) (.cut 1 (.alt (.tie 0 1 2) (.cut 3 (.alt (.alt (.tie 0 3 2) (.tie 0 3 3)) (.alt (.tie 1 3 2) (.cut 7 (.alt (.tie 0 7 3) (.tie 1 7 2)) (.pack [(1,6,8)])))) (.pack [(0,2,4)]))) (.pack [(0,3,4),(6,7,8)]))))) (.alt (.pack [(2,4,6),(1,3,5),(3,4,8)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(3,4,8)])) (.pack [(3,4,7)]))))
theorem a0369 : certify 2034032 t0369 = true := by decide +kernel
#print axioms a0369
def t0370 : Ticket := .alt (.pack [(0,2,5),(6,7,8),(1,6,7),(1,6,8),(2,4,8),(2,6,8),(2,4,6),(1,3,4),(2,6,7),(5,6,7),(3,4,7),(2,4,7)]) (.cut 4 (.cut 0 (.alt (.alt (.tie 0 4 2) (.tie 0 4 3)) (.alt (.tie 0 4 4) (.cut 5 (.alt (.alt (.tie 0 5 2) (.alt (.tie 4 5 2) (.tie 4 5 4))) (.alt (.tie 4 5 5) (.alt (.tie 4 5 6) (.cut 1 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 1 4 3) (.alt (.tie 1 5 2) (.cut 2 (.tie 0 2 2) (.pack [(6,7,8)]))))) (.alt (.pack [(2,4,6),(3,4,8)]) (.cut 7 (.alt (.tie 0 7 2) (.tie 4 7 3)) (.pack [(0,2,5)]))))))) (.alt (.pack [(2,6,7),(2,6,8),(6,7,8),(2,4,8),(2,4,7),(0,2,7)]) (.cut 7 (.alt (.tie 0 7 2) (.alt (.tie 4 7 4) (.cut 3 (.tie 3 7 2) (.pack [(2,4,8)])))) (.pack [(2,6,8),(0,2,5)])))))) (.pack [(1,3,4),(1,6,7)])) (.pack [(0,1,3)]))
theorem a0370 : certify 2034280 t0370 = true := by decide +kernel
#print axioms a0370
def t0371 : Ticket := .alt (.pack [(1,2,6),(0,2,5),(1,3,4),(0,3,4),(4,7,8),(1,6,8),(1,4,6),(1,3,6)]) (.cut 1 (.cut 0 (.alt (.tie 0 1 3) (.cut 4 (.alt (.alt (.tie 0 4 3) (.tie 0 4 4)) (.alt (.tie 1 4 3) (.tie 1 4 4))) (.pack [(1,3,8),(0,3,8)]))) (.pack [(4,5,8)])) (.pack [(4,6,8)]))
theorem a0371 : certify 2038305 t0371 = true := by decide +kernel
#print axioms a0371
def t0372 : Ticket := .alt (.pack [(2,5,6),(1,6,7),(6,7,8),(1,6,8),(2,4,6),(2,4,8),(2,4,5),(2,6,8),(2,3,8),(2,5,8),(5,7,8),(2,6,7),(2,5,7),(4,7,8),(2,3,6),(3,7,8),(2,3,5),(0,5,7)]) (.cut 4 (.cut 3 (.alt (.alt (.tie 3 4 3) (.tie 3 4 4)) (.alt (.tie 3 4 5) (.alt (.tie 3 4 6) (.cut 6 (.alt (.alt (.tie 3 6 3) (.tie 3 6 5)) (.alt (.tie 4 6 3) (.alt (.tie 4 6 5) (.cut 5 (.alt (.alt (.tie 3 5 3) (.alt (.tie 3 5 5) (.tie 4 5 3))) (.alt (.alt (.tie 4 5 5) (.tie 5 6 3)) (.alt (.tie 5 6 6) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.tie 1 6 3)) (.alt (.pack [(0,4,8),(0,3,8)]) (.cut 7 (.alt (.tie 3 7 4) (.tie 4 7 4)) (.pack [(2,4,6)])))) (.pack [(1,6,7)]))))) (.alt (.pack [(2,6,7),(2,6,8),(4,7,8),(3,7,8),(2,4,8),(2,3,8)]) (.cut 8 (.alt (.alt (.tie 3 8 4) (.tie 3 8 5)) (.alt (.tie 4 8 4) (.tie 4 8 5))) (.alt (.pack [(1,6,7)]) (.cut 7 (.cut 2 (.tie 2 7 2) (.pack [(5,6,7)])) (.pack [(2,5,6)]))))))))) (.alt (.pack [(2,5,7),(2,4,8),(2,3,8),(2,5,8),(4,7,8),(3,7,8)]) (.cut 0 (.alt (.tie 0 3 3) (.alt (.tie 0 4 3) (.cut 1 (.alt (.tie 0 1 2) (.alt (.tie 1 3 3) (.tie 1 4 3))) (.pack [(2,4,6),(2,3,6)])))) (.pack [(2,4,5),(2,3,5),(1,4,7),(1,3,7)]))))))) (.pack [(0,1,4)])) (.pack [(0,1,3)]))
theorem a0372 : certify 2064994 t0372 = true := by decide +kernel
#print axioms a0372
def t0373 : Ticket := .pack [(6,7,8),(2,5,6),(2,6,7),(2,4,6),(2,4,5),(2,6,8),(2,3,6)]
theorem a0373 : certify 2065506 t0373 = true := by decide +kernel
#print axioms a0373
def t0374 : Ticket := .pack [(4,5,6),(2,3,6),(1,3,5)]
theorem a0374 : certify 259964 t0374 = true := by decide +kernel
#print axioms a0374
def t0375 : Ticket := .pack [(4,5,6),(2,3,5),(1,3,4)]
theorem a0375 : certify 454524 t0375 = true := by decide +kernel
#print axioms a0375
end Formal384b.Q13NineWord
