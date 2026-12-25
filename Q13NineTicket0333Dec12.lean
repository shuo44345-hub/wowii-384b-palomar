module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0333 : Ticket := .alt (.pack [(6,7,8),(1,4,8),(4,7,8),(3,6,7),(3,6,8),(0,1,5),(2,6,7),(1,4,7),(2,6,8),(2,3,4),(5,6,7),(0,2,3),(3,7,8),(3,4,7),(2,4,7),(2,7,8),(4,6,7),(5,6,8),(3,4,6),(2,4,6),(1,4,6)]) (.cut 0 (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.tie 0 1 2)) (.alt (.tie 0 1 3) (.alt (.tie 0 1 4) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 0 5 2) (.tie 0 5 3))) (.alt (.alt (.tie 0 5 4) (.tie 1 5 2)) (.alt (.tie 1 5 3) (.cut 4 (.alt (.alt (.tie 0 4 3) (.alt (.tie 0 4 4) (.tie 4 5 3))) (.alt (.alt (.tie 4 5 4) (.tie 4 5 5)) (.alt (.tie 4 5 6) (.cut 3 (.alt (.alt (.alt (.tie 0 3 3) (.tie 1 3 2)) (.alt (.tie 3 4 4) (.alt (.tie 3 4 5) (.tie 3 4 6)))) (.alt (.alt (.tie 3 5 2) (.tie 3 5 3)) (.alt (.tie 3 5 5) (.alt (.tie 3 5 6) (.cut 2 (.alt (.tie 0 2 3) (.tie 2 3 4)) (.pack [(3,4,8),(1,4,8),(1,4,7)])))))) (.alt (.pack [(0,2,8),(2,4,8),(1,4,8),(2,4,7),(1,4,7)]) (.cut 2 (.alt (.alt (.tie 0 2 3) (.tie 1 2 2)) (.alt (.tie 2 4 4) (.tie 2 5 5))) (.alt (.pack [(1,4,8),(1,4,7)]) (.cut 7 (.alt (.tie 4 7 4) (.cut 6 (.cut 8 (.cap 6 [(0,3,0),(1,2,0),(2,5,0),(3,5,0),(4,4,0),(5,5,0),(6,7,0)]) (.fee 8 (.crowded [0, 1, 4, 5, 6, 7]) (.fee 3 (.crowded [0, 1, 4, 5, 6, 7]) (.fee 2 (.crowded [0, 1, 4, 5, 6, 7]) (.cap 7 [(0,3,0),(1,2,0),(2,5,1),(3,5,1),(4,4,0),(5,5,0),(6,7,0),(7,6,0)]))))) (.pack [(0,1,5)]))) (.pack [(1,4,8)]))))))))) (.alt (.pack [(0,2,3)]) (.cut 3 (.alt (.tie 1 3 2) (.alt (.tie 3 5 2) (.cut 2 (.tie 2 5 2) (.pack [(4,7,8)])))) (.pack [(2,4,8),(0,2,7)]))))))) (.alt (.pack [(1,4,6),(1,6,7),(1,6,8),(3,6,8),(1,4,8),(0,1,8),(6,7,8),(1,4,7)]) (.cut 4 (.alt (.tie 0 4 3) (.cut 6 (.alt (.tie 4 6 4) (.alt (.tie 4 6 5) (.cut 7 (.alt (.tie 0 7 3) (.alt (.tie 1 7 2) (.tie 4 7 4))) (.pack [(3,6,8),(1,6,8)])))) (.pack [(0,1,5),(0,1,7)]))) (.pack [(0,2,3)]))))))) (.alt (.pack [(0,5,8),(4,6,7),(4,7,8),(5,6,7),(5,6,8),(4,6,8),(4,5,8),(0,5,7)]) (.cut 3 (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.tie 2 3 4))) (.pack [(0,3,5),(4,6,7),(4,5,8)])))) (.pack [(0,2,5),(4,6,7),(4,5,8)])))) (.pack [(2,3,4),(1,5,6)]))
theorem a0333 : certify 1007848 t0333 = true := by decide +kernel
#print axioms a0333
def t0334 : Ticket := .pack [(5,6,7),(4,7,8)]
theorem a0334 : certify 1009200 t0334 = true := by decide +kernel
#print axioms a0334
def t0335 : Ticket := .alt (.pack [(1,5,6),(1,3,8),(2,7,8),(0,5,6),(1,2,8),(0,5,8),(1,3,7),(2,4,6),(3,7,8),(1,2,7),(0,3,7),(4,6,7),(1,3,5),(4,7,8),(5,6,7),(6,7,8),(3,4,7),(1,3,6),(1,2,5),(0,7,8)]) (.cut 3 (.cut 2 (.alt (.alt (.tie 2 3 2) (.tie 2 3 3)) (.alt (.tie 2 3 4) (.alt (.tie 2 3 6) (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 3 2) (.cut 0 (.alt (.tie 0 1 2) (.cut 5 (.alt (.tie 0 5 3) (.alt (.tie 2 5 4) (.tie 3 5 4))) (.pack [(1,6,7),(1,3,7),(1,3,8),(1,2,7)]))) (.alt (.pack [(3,4,8),(2,4,8),(3,4,7),(2,4,7)]) (.cut 6 (.alt (.tie 2 6 4) (.tie 3 6 4)) (.pack [(1,3,5),(1,2,5)])))))) (.alt (.pack [(0,5,6),(6,7,8),(5,6,8),(5,6,7)]) (.cut 7 (.alt (.tie 2 7 4) (.tie 3 7 4)) (.pack [(5,6,8)]))))))) (.pack [(0,3,4),(1,3,8)])) (.pack [(0,2,4),(1,2,8)]))
theorem a0335 : certify 1009953 t0335 = true := by decide +kernel
#print axioms a0335
def t0336 : Ticket := .alt (.pack [(5,6,7),(2,5,6),(4,7,8),(1,5,6),(2,4,6),(1,5,7),(2,6,7),(1,4,5),(2,6,8),(1,5,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.tie 6 7 4)) (.pack [(1,5,7)])) (.pack [(5,6,8)]))
theorem a0336 : certify 1025136 t0336 = true := by decide +kernel
#print axioms a0336
def t0337 : Ticket := .alt (.pack [(2,5,6),(5,6,7),(1,5,6),(5,6,8),(2,4,8),(6,7,8),(2,4,7),(1,3,8),(1,3,7)]) (.cut 8 (.cut 6 (.alt (.tie 6 8 2) (.cut 7 (.tie 6 7 2) (.pack [(4,6,8)]))) (.pack [(4,7,8)])) (.pack [(5,6,7),(4,6,7)]))
theorem a0337 : certify 1033328 t0337 = true := by decide +kernel
#print axioms a0337
def t0338 : Ticket := .alt (.pack [(4,5,6),(2,6,7),(2,6,8),(6,7,8),(4,6,8),(4,5,8),(0,4,6),(4,6,7),(4,5,7),(0,4,5),(5,7,8),(2,4,6),(3,7,8),(1,4,5)]) (.cut 7 (.cut 0 (.alt (.tie 0 7 2) (.alt (.tie 0 7 3) (.cut 4 (.tie 4 7 3) (.pack [(6,7,8),(5,7,8)])))) (.pack [(2,4,6),(1,4,5)])) (.pack [(4,5,6),(4,6,8),(4,5,8)]))
theorem a0338 : certify 1291568 t0338 = true := by decide +kernel
#print axioms a0338
def t0339 : Ticket := .pack [(5,7,8),(4,6,8),(4,6,7),(3,6,7),(3,6,8),(5,6,8),(5,6,7),(6,7,8)]
theorem a0339 : certify 1428784 t0339 = true := by decide +kernel
#print axioms a0339
end Formal384b.Q13NineWord
