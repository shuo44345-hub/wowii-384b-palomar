module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0295 : Ticket := .alt (.pack [(2,5,6),(4,7,8),(2,3,8),(1,4,6),(0,4,5),(2,4,8),(2,4,7),(2,3,7),(3,7,8),(1,6,8),(0,5,8),(2,3,6),(2,3,5),(1,3,6),(0,3,5),(1,6,7),(0,5,7),(2,4,6),(2,4,5),(1,7,8),(0,7,8)]) (.cut 4 (.cut 3 (.alt (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.tie 3 4 4))) (.alt (.tie 3 4 5) (.alt (.tie 3 4 6) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 3 2)) (.alt (.tie 2 4 2) (.cut 7 (.alt (.alt (.tie 2 7 2) (.alt (.tie 3 7 4) (.tie 3 7 6))) (.alt (.tie 4 7 4) (.alt (.tie 4 7 6) (.cut 6 (.alt (.alt (.tie 3 6 4) (.tie 4 6 4)) (.alt (.tie 6 7 3) (.cut 5 (.alt (.alt (.tie 3 5 4) (.tie 4 5 4)) (.alt (.tie 5 6 3) (.tie 5 7 3))) (.alt (.pack [(2,6,7),(2,4,7),(2,6,8)]) (.cut 1 (.tie 1 2 2) (.pack [(2,4,6)])))))) (.alt (.pack [(2,5,7),(2,4,7),(2,4,8),(2,3,7)]) (.cut 0 (.tie 0 2 2) (.pack [(2,5,7),(2,4,5)]))))))) (.alt (.pack [(2,5,6)]) (.cut 8 (.alt (.tie 3 8 4) (.alt (.tie 4 8 4) (.cut 6 (.alt (.tie 3 6 4) (.alt (.tie 4 6 4) (.cut 5 (.alt (.tie 3 5 4) (.tie 4 5 4)) (.pack [(2,6,8)])))) (.pack [(2,5,8),(2,4,8)])))) (.pack [(2,5,6)])))))) (.alt (.pack [(4,7,8),(3,7,8),(5,6,8),(6,7,8),(5,7,8),(1,6,7),(0,5,7)]) (.cut 1 (.alt (.alt (.tie 1 3 2) (.tie 1 3 3)) (.alt (.tie 1 4 2) (.alt (.tie 1 4 3) (.cut 7 (.alt (.alt (.tie 3 7 4) (.tie 3 7 6)) (.alt (.tie 4 7 4) (.tie 4 7 6))) (.pack [(2,5,6)]))))) (.pack [(0,5,6),(0,4,7),(0,3,7)]))))))) (.alt (.pack [(0,1,4),(4,7,8),(2,4,8)]) (.cut 7 (.alt (.tie 4 7 2) (.cut 8 (.tie 4 8 5) (.pack [(0,1,4)]))) (.pack [(2,5,6)])))) (.alt (.pack [(0,1,3),(3,7,8),(2,3,8)]) (.cut 8 (.cut 3 (.alt (.tie 3 8 5) (.cut 7 (.tie 3 7 2) (.pack [(2,5,6)]))) (.pack [(0,1,4),(0,1,8)])) (.pack [(0,1,3)]))))
theorem a0295 : certify 1016418 t0295 = true := by decide +kernel
#print axioms a0295
def t0296 : Ticket := .alt (.pack [(4,5,6),(3,6,8),(3,6,7),(6,7,8),(4,6,8),(4,5,8),(4,6,7),(3,4,6),(4,5,7),(5,7,8),(2,5,8),(2,5,7)]) (.cut 7 (.cut 4 (.tie 4 7 2) (.pack [(6,7,8),(5,7,8)])) (.pack [(4,6,8),(4,5,8)]))
theorem a0296 : certify 1168944 t0296 = true := by decide +kernel
#print axioms a0296
def t0297 : Ticket := .alt (.pack [(6,7,8),(4,5,8),(4,6,7),(0,1,4),(4,6,8),(4,5,6),(5,7,8),(2,3,5)]) (.cut 5 (.cut 1 (.alt (.tie 1 5 2) (.cut 0 (.tie 0 1 3) (.pack [(1,4,8)]))) (.pack [(0,4,6)])) (.pack [(3,6,7)]))
theorem a0297 : certify 1234480 t0297 = true := by decide +kernel
#print axioms a0297
def t0298 : Ticket := .alt (.pack [(6,7,8),(5,7,8),(5,6,8),(5,6,7),(3,4,6),(4,6,8),(4,6,7),(3,6,8),(3,6,7),(2,5,8),(2,5,7),(1,5,8),(1,5,7)]) (.cut 0 (.cut 4 (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.cut 2 (.alt (.alt (.tie 2 4 2) (.tie 2 4 3)) (.alt (.tie 2 4 4) (.cut 3 (.alt (.alt (.tie 0 3 2) (.tie 2 3 2)) (.alt (.tie 3 4 2) (.cut 1 (.tie 1 3 2) (.pack [(5,7,8)])))) (.pack [(6,7,8),(5,6,8),(5,6,7)])))) (.alt (.pack [(1,5,8),(1,5,7),(5,7,8)]) (.cut 3 (.alt (.tie 0 3 2) (.alt (.tie 3 4 2) (.cut 1 (.tie 1 3 2) (.pack [(5,7,8)])))) (.pack [(6,7,8)])))))) (.alt (.pack [(6,7,8),(3,6,7),(3,6,8)]) (.cut 3 (.alt (.tie 0 3 2) (.cut 1 (.tie 1 3 2) (.pack [(5,7,8)]))) (.pack [(6,7,8)])))) (.pack [(3,4,6)]))
theorem a0298 : certify 1396016 t0298 = true := by decide +kernel
#print axioms a0298
def t0299 : Ticket := .alt (.pack [(4,6,8),(4,6,7),(3,6,8),(6,7,8),(3,6,7),(5,6,7),(2,5,8),(5,6,8),(1,5,8),(2,5,7),(1,5,7),(5,7,8)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.cut 4 (.alt (.tie 0 4 2) (.alt (.tie 0 4 3) (.cut 3 (.alt (.alt (.tie 0 3 2) (.tie 0 3 3)) (.alt (.tie 3 4 2) (.tie 3 4 3))) (.alt (.pack [(6,7,8),(5,6,8),(5,6,7),(2,5,8),(2,5,7),(1,5,8),(1,5,7),(4,6,8),(4,6,7)]) (.cut 8 (.tie 4 8 3) (.pack [(5,6,7)])))))) (.alt (.pack [(6,7,8),(3,6,8),(3,6,7),(5,6,8),(5,6,7),(2,5,8),(2,5,7),(1,5,8),(1,5,7)]) (.cut 3 (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 8 (.tie 3 8 3) (.pack [(5,6,7)])))) (.pack [(6,7,8),(0,6,7)]))))) (.alt (.pack [(4,6,7),(2,5,7),(4,6,8),(3,6,8),(3,6,7),(2,5,8),(1,5,8),(1,5,7),(2,4,8),(2,4,7),(2,3,8),(2,3,7)]) (.cut 4 (.cut 3 (.tie 3 4 3) (.pack [(2,4,6),(1,4,6)])) (.pack [(2,3,6),(1,3,6)]))))
theorem a0299 : certify 1426544 t0299 = true := by decide +kernel
#print axioms a0299
def t0300 : Ticket := .alt (.pack [(6,7,8),(4,6,7),(4,6,8),(5,6,7),(3,5,8),(5,7,8),(3,5,7),(2,5,8),(2,5,7)]) (.cut 4 (.cut 0 (.alt (.tie 0 4 2) (.cut 1 (.tie 1 4 2) (.pack [(3,5,7),(2,5,7)]))) (.pack [(4,6,8),(3,5,8),(3,5,7),(3,4,8),(2,4,8)])) (.pack [(6,7,8)]))
theorem a0300 : certify 1461552 t0300 = true := by decide +kernel
#print axioms a0300
end Formal384b.Q13NineWord
