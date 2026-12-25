module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0288 : Ticket := .alt (.pack [(4,5,8),(4,5,6),(2,5,8),(5,6,7),(2,5,7),(3,4,6),(4,5,7),(6,7,8),(5,6,8),(2,3,5),(3,6,7)]) (.cut 7 (.cut 5 (.tie 5 7 3) (.pack [(6,7,8)])) (.pack [(5,6,8)]))
theorem a0288 : certify 644656 t0288 = true := by decide +kernel
#print axioms a0288
def t0289 : Ticket := .pack [(4,5,8),(6,7,8),(5,6,7),(4,5,7),(3,5,8)]
theorem a0289 : certify 714288 t0289 = true := by decide +kernel
#print axioms a0289
def t0290 : Ticket := .alt (.pack [(2,5,8),(3,5,6),(4,7,8),(4,6,8),(4,6,7),(1,7,8),(0,7,8),(2,7,8),(3,6,8),(2,5,7),(0,1,3),(1,4,7),(0,4,7)]) (.cut 7 (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 7 2) (.cut 5 (.alt (.tie 3 5 2) (.alt (.tie 5 7 3) (.cut 1 (.alt (.tie 1 3 2) (.tie 1 5 3)) (.pack [(0,3,8)])))) (.pack [(3,6,8),(3,6,7)])))) (.alt (.pack [(5,6,7)]) (.cut 5 (.tie 5 7 3) (.pack [(6,7,8)])))) (.pack [(3,5,6)]))
theorem a0290 : certify 839216 t0290 = true := by decide +kernel
#print axioms a0290
def t0291 : Ticket := .alt (.pack [(5,6,7),(4,7,8),(5,6,8),(1,2,5),(3,6,7),(3,6,8),(6,7,8),(4,5,8),(3,4,6),(1,5,7),(5,7,8),(4,6,7),(1,5,8),(4,5,6),(3,5,6)]) (.cut 0 (.cut 3 (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 1 (.alt (.alt (.tie 0 1 3) (.tie 1 3 2)) (.alt (.tie 1 3 3) (.cut 5 (.alt (.alt (.tie 0 5 3) (.tie 1 5 2)) (.alt (.tie 1 5 3) (.tie 3 5 2))) (.pack [(3,6,7),(6,7,8),(3,6,8)])))) (.alt (.pack [(2,5,6),(3,5,6),(2,5,8)]) (.cut 5 (.alt (.tie 0 5 3) (.tie 3 5 2)) (.pack [(3,6,7)])))))) (.alt (.pack [(4,7,8),(6,7,8),(4,6,8),(4,6,7)]) (.cut 2 (.alt (.tie 0 2 2) (.cut 5 (.tie 2 5 2) (.pack [(6,7,8)]))) (.pack [(4,7,8)])))) (.pack [(1,2,5),(3,4,6),(3,4,8)]))
theorem a0291 : certify 871728 t0291 = true := by decide +kernel
#print axioms a0291
def t0292 : Ticket := .alt (.pack [(2,5,8),(3,6,8),(5,6,7),(1,5,8),(5,6,8),(3,6,7),(6,7,8),(4,7,8),(2,5,7),(1,5,7),(2,4,7),(1,4,7),(2,5,6),(1,5,6),(2,4,8),(2,4,5),(1,4,8),(1,4,5)]) (.cut 3 (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 3 2)) (.alt (.tie 2 3 3) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 2 2) (.tie 0 2 3))) (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 5 (.alt (.alt (.tie 0 5 3) (.tie 2 5 3)) (.alt (.tie 3 5 4) (.cut 4 (.tie 3 4 2) (.pack [(1,5,8),(1,5,7)])))) (.pack [(3,6,8),(3,6,7),(6,7,8)]))))) (.alt (.pack [(2,4,7),(1,4,8),(1,4,7),(2,4,8),(1,3,8),(3,6,7),(2,3,8),(2,5,8),(2,3,7)]) (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.tie 1 3 3))) (.pack [(2,4,5),(5,6,7)])))))) (.alt (.pack [(4,7,8),(1,4,5),(5,6,7),(1,5,8),(5,6,8),(1,5,7),(3,6,7),(3,6,8),(0,1,3)]) (.cut 1 (.alt (.tie 1 3 2) (.alt (.tie 1 3 3) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 5 (.alt (.tie 1 5 3) (.tie 3 5 4)) (.pack [(6,7,8),(3,6,8),(3,6,7)]))))) (.pack [(1,4,7),(1,4,8),(1,4,5)])))) (.pack [(4,7,8),(4,5,6)])))) (.alt (.pack [(6,7,8),(5,6,8),(2,5,6),(1,5,6),(5,6,7),(0,2,4),(0,1,4)]) (.cut 5 (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.tie 5 7 4)) (.alt (.pack [(5,6,8)]) (.cut 8 (.tie 5 8 4) (.pack [(5,6,7)])))) (.pack [(6,7,8)]))))
theorem a0292 : certify 902256 t0292 = true := by decide +kernel
#print axioms a0292
end Formal384b.Q13NineWord
