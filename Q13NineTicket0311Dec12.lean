module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0311 : Ticket := .alt (.pack [(4,5,6),(3,6,8),(3,6,7),(2,5,8),(2,5,7),(0,4,8),(1,3,6),(3,7,8),(2,7,8),(2,4,5),(0,2,4),(0,3,4),(0,1,3),(0,1,2),(3,4,6),(1,7,8),(0,7,8),(1,3,8),(1,3,7),(1,2,8),(1,2,7)]) (.cut 3 (.cut 2 (.alt (.alt (.tie 2 3 2) (.tie 2 3 3)) (.alt (.tie 2 3 4) (.alt (.tie 2 3 5) (.cut 4 (.alt (.alt (.alt (.tie 2 4 2) (.tie 2 4 3)) (.alt (.tie 2 4 4) (.tie 2 4 5))) (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 3 4 4) (.alt (.tie 3 4 5) (.cut 0 (.alt (.alt (.tie 0 2 2) (.tie 0 2 3)) (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 6 (.alt (.tie 0 6 2) (.tie 3 6 3)) (.alt (.pack [(5,7,8),(4,5,8),(3,7,8)]) (.cut 5 (.tie 2 5 3) (.pack [(0,4,7)]))))))) (.pack [(1,3,6),(1,2,8)])))))) (.alt (.pack [(5,6,7),(5,6,8),(0,3,6)]) (.cut 7 (.alt (.alt (.tie 2 7 2) (.tie 2 7 3)) (.alt (.tie 3 7 2) (.tie 3 7 3))) (.pack [(4,5,6)]))))))) (.alt (.pack [(0,1,3)]) (.cut 6 (.tie 3 6 2) (.pack [(3,7,8)])))) (.alt (.pack [(0,1,2)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(4,5,6),(0,1,2)])) (.pack [(4,5,6),(0,1,2)]))))
theorem a0311 : certify 122672 t0311 = true := by decide +kernel
#print axioms a0311
def t0312 : Ticket := .alt (.pack [(3,6,8),(3,6,7),(4,5,6),(1,2,3),(5,7,8),(2,7,8),(4,7,8),(0,4,5),(2,3,6),(0,1,2),(1,3,6),(1,7,8),(6,7,8),(3,7,8),(3,5,6),(3,4,6),(0,2,5),(0,4,8),(0,4,7),(0,1,5),(0,7,8)]) (.cut 0 (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 0 5 2)) (.alt (.tie 0 5 3) (.cut 4 (.alt (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 0 4 2)) (.alt (.tie 0 4 3) (.tie 4 5 2))) (.alt (.alt (.tie 4 5 3) (.tie 4 5 4)) (.alt (.tie 4 5 5) (.cut 6 (.alt (.alt (.tie 0 6 2) (.alt (.tie 0 6 3) (.tie 4 6 2))) (.alt (.tie 4 6 3) (.alt (.tie 5 6 2) (.tie 5 6 3)))) (.pack [(0,4,5),(3,7,8)]))))) (.alt (.pack [(3,5,6),(0,5,8),(0,5,7),(5,6,8),(3,6,8),(0,2,5),(0,1,5)]) (.cut 7 (.alt (.alt (.tie 0 7 2) (.tie 5 7 3)) (.alt (.tie 5 7 4) (.tie 5 7 5))) (.alt (.pack [(3,5,6),(0,5,8)]) (.cut 6 (.tie 5 6 3) (.pack [(5,7,8)])))))))) (.alt (.pack [(3,4,6),(0,4,8),(0,4,7),(4,6,7),(4,6,8),(0,2,4),(0,1,4),(3,6,8)]) (.cut 6 (.alt (.tie 0 6 2) (.alt (.tie 0 6 3) (.cut 3 (.alt (.alt (.tie 0 3 2) (.tie 3 6 2)) (.alt (.tie 3 6 3) (.cut 7 (.tie 6 7 3) (.pack [(3,6,8)])))) (.pack [(0,1,2)])))) (.pack [(4,7,8),(3,7,8)])))) (.pack [(4,5,6),(1,2,3)]))
theorem a0312 : certify 128804 t0312 = true := by decide +kernel
#print axioms a0312
def t0313 : Ticket := .alt (.pack [(4,5,6),(3,7,8),(1,5,8),(0,4,8),(3,6,7),(1,7,8),(0,7,8)]) (.cut 7 (.cut 5 (.alt (.tie 5 7 3) (.cut 4 (.tie 4 7 3) (.pack [(5,6,7)]))) (.alt (.pack [(4,6,7),(3,6,7)]) (.cut 4 (.tie 4 7 3) (.pack [(6,7,8)])))) (.pack [(4,5,6)]))
theorem a0313 : certify 259376 t0313 = true := by decide +kernel
#print axioms a0313
def t0314 : Ticket := .alt (.pack [(0,2,4),(0,1,3),(3,4,6),(1,2,5),(4,6,8),(2,5,8),(5,6,8),(5,6,7),(3,6,8),(1,5,8),(4,5,6),(3,5,6),(2,5,6),(1,5,6),(2,4,6),(2,4,5),(0,4,6),(0,3,6),(3,6,7),(1,5,7)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.cut 4 (.alt (.tie 0 4 2) (.cut 2 (.alt (.tie 0 2 2) (.alt (.tie 2 4 2) (.tie 2 4 3))) (.pack [(4,5,6)]))) (.alt (.pack [(2,5,6),(0,2,7),(0,2,8)]) (.cut 3 (.tie 0 3 2) (.pack [(1,5,6)]))))) (.alt (.pack [(3,4,6),(1,2,5),(2,4,8),(2,4,7)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 5) (.cut 6 (.alt (.tie 6 7 5) (.alt (.tie 6 8 5) (.cut 5 (.alt (.tie 5 6 4) (.alt (.tie 5 7 5) (.tie 5 8 5))) (.pack [(2,4,6),(1,2,8),(1,2,7)])))) (.pack [(2,4,5),(3,4,8),(3,4,7)]))) (.pack [(3,4,6),(1,2,5)])) (.pack [(3,4,6),(1,2,5)]))))
theorem a0314 : certify 380272 t0314 = true := by decide +kernel
#print axioms a0314
end Formal384b.Q13NineWord
