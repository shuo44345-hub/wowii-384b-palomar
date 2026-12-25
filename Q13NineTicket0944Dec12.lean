module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0944 : Ticket := .alt (.pack [(1,7,8),(0,6,8),(0,6,7),(3,4,6),(0,7,8),(0,2,8),(0,2,7),(2,4,7),(2,7,8),(2,4,8),(2,4,5),(0,2,5)]) (.cut 4 (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 3 4 2) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 3 5 2) (.tie 4 5 3))) (.alt (.pack [(3,4,6),(1,3,8),(2,4,8),(2,4,7),(1,3,7)]) (.cut 6 (.alt (.tie 3 6 2) (.tie 4 6 3)) (.pack [(0,7,8),(2,4,7),(1,3,8)])))))) (.alt (.pack [(1,7,8)]) (.cut 5 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 2 (.alt (.tie 2 4 2) (.alt (.tie 2 5 2) (.tie 2 5 3))) (.pack [(0,1,5)])))) (.pack [(0,1,6)])))) (.pack [(0,2,5),(0,6,7)]))
theorem a0944 : certify 1068365 t0944 = true := by decide +kernel
#print axioms a0944
def t0945 : Ticket := .alt (.pack [(1,7,8),(0,7,8),(0,2,7),(0,6,7),(0,6,8),(0,2,8),(4,6,8)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 3) (.cut 3 (.alt (.tie 3 4 2) (.tie 3 5 2)) (.pack [(1,7,8),(4,6,8),(4,6,7)]))) (.pack [(1,3,5),(0,2,5)])) (.pack [(3,4,6),(2,4,8),(1,3,8),(1,3,7)]))
theorem a0945 : certify 1068397 t0945 = true := by decide +kernel
#print axioms a0945
def t0946 : Ticket := .alt (.pack [(0,1,6),(1,6,8),(0,6,8),(1,6,7),(0,6,7),(4,6,8),(1,3,8),(0,2,8),(1,3,7),(0,7,8),(4,6,7),(1,3,5),(2,4,8),(3,4,8),(1,7,8),(0,2,7),(3,4,7),(2,4,7),(0,2,5),(3,7,8),(2,7,8),(1,4,6),(0,4,6)]) (.cut 4 (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.tie 1 4 2)) (.alt (.tie 1 4 3) (.alt (.tie 1 4 4) (.cut 0 (.alt (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 1 2)) (.alt (.tie 0 1 3) (.tie 0 1 4))) (.alt (.alt (.tie 0 4 2) (.tie 0 4 3)) (.alt (.tie 0 4 4) (.cut 6 (.tie 4 6 3) (.pack [(4,7,8)]))))) (.alt (.pack [(2,7,8),(4,6,7),(4,6,8),(2,4,7),(1,6,8),(1,6,7)]) (.cut 7 (.alt (.tie 4 7 2) (.cut 3 (.alt (.tie 3 4 3) (.alt (.tie 3 7 2) (.cut 6 (.tie 4 6 3) (.pack [(4,7,8)])))) (.pack [(2,4,5),(1,7,8)]))) (.pack [(0,6,8)]))))))) (.alt (.pack [(3,7,8),(4,6,7),(4,6,8),(3,4,6),(0,6,8),(0,6,7),(3,4,5)]) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 4 2)) (.alt (.tie 0 4 3) (.cut 7 (.alt (.tie 4 7 2) (.cut 2 (.alt (.tie 2 4 3) (.alt (.tie 2 7 2) (.cut 6 (.tie 4 6 3) (.pack [(4,7,8)])))) (.pack [(3,4,5),(0,7,8)]))) (.pack [(1,6,8)])))) (.alt (.pack [(4,6,7),(4,6,8),(1,6,8),(1,6,7),(2,7,8),(2,4,7)]) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 7 (.alt (.tie 3 7 2) (.tie 4 7 2)) (.pack [(1,6,8),(0,6,8)])))) (.pack [(1,7,8),(2,4,5)])))))) (.alt (.pack [(1,3,5),(0,2,5),(1,3,6),(2,3,8),(2,3,7),(0,2,6),(3,7,8),(2,7,8)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 3) (.alt (.tie 7 8 6) (.cut 5 (.tie 5 7 2) (.pack [(3,4,8),(2,4,8)])))) (.pack [(1,3,5),(0,2,5)])) (.pack [(1,3,5),(0,2,5)]))))
theorem a0946 : certify 1198413 t0946 = true := by decide +kernel
#print axioms a0946
def t0947 : Ticket := .alt (.pack [(1,6,7),(1,6,8),(2,4,6),(0,7,8),(0,6,7),(4,6,7),(0,6,8),(0,2,7),(6,7,8),(4,6,8),(0,2,8),(2,7,8),(1,7,8),(1,3,8),(1,3,7)]) (.cut 4 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 4 5 3) (.cut 1 (.alt (.tie 1 4 2) (.tie 1 5 3)) (.pack [(0,6,8),(0,6,7)])))) (.alt (.pack [(0,1,6)]) (.cut 6 (.alt (.tie 4 6 2) (.cut 7 (.tie 6 7 2) (.pack [(0,1,6)]))) (.pack [(0,7,8),(3,4,7)])))) (.pack [(0,2,5),(6,7,8)]))
theorem a0947 : certify 1198445 t0947 = true := by decide +kernel
#print axioms a0947
def t0948 : Ticket := .pack [(1,6,7),(1,6,8),(0,1,6),(0,6,7),(4,6,7),(6,7,8)]
theorem a0948 : certify 1199469 t0948 = true := by decide +kernel
#print axioms a0948
end Formal384b.Q13NineWord
