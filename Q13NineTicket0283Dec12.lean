module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0283 : Ticket := .alt (.pack [(4,6,8),(1,5,8),(2,6,8),(3,5,8),(5,6,8),(5,6,7),(4,6,7),(3,5,7),(2,6,7),(1,5,7),(2,3,6),(1,4,5),(4,7,8),(4,5,6),(3,7,8),(3,5,6),(0,2,3),(0,1,4),(0,1,2),(2,4,6),(1,3,5),(0,4,6)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 1 2) (.tie 0 1 3))) (.alt (.tie 0 2 2) (.alt (.tie 0 2 3) (.cut 4 (.alt (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 0 4 3)) (.alt (.tie 0 4 4) (.tie 1 4 3))) (.alt (.alt (.tie 1 4 4) (.tie 2 4 2)) (.alt (.tie 2 4 3) (.cut 6 (.alt (.tie 1 6 4) (.alt (.tie 2 6 3) (.tie 2 6 4))) (.alt (.pack [(1,5,7),(5,7,8),(1,5,8)]) (.cut 7 (.tie 2 7 4) (.pack [(5,6,8)]))))))) (.alt (.pack [(2,6,8),(6,7,8),(2,6,7),(5,6,7),(1,5,8),(1,5,7)]) (.cut 3 (.alt (.alt (.tie 0 3 4) (.tie 1 3 2)) (.alt (.tie 1 3 3) (.alt (.tie 2 3 4) (.cut 7 (.alt (.tie 0 7 2) (.tie 1 7 4)) (.pack [(4,6,8)]))))) (.pack [(0,1,2)]))))))) (.alt (.pack [(2,3,8),(1,4,8),(2,3,7),(1,4,7),(4,6,8),(4,6,7),(4,7,8),(1,2,8),(3,5,8)]) (.cut 6 (.alt (.alt (.tie 1 6 2) (.alt (.tie 1 6 3) (.tie 1 6 4))) (.alt (.alt (.tie 2 6 2) (.tie 2 6 3)) (.alt (.tie 2 6 4) (.cut 5 (.alt (.alt (.tie 1 5 3) (.tie 2 5 2)) (.alt (.tie 2 5 3) (.tie 2 5 4))) (.pack [(2,3,6),(1,2,6),(6,7,8),(2,6,7),(2,3,7)]))))) (.alt (.pack [(1,4,5),(4,7,8),(1,5,7),(1,4,7),(1,5,8),(1,2,5),(1,4,8)]) (.cut 5 (.alt (.tie 1 5 3) (.alt (.tie 2 5 2) (.tie 2 5 3))) (.pack [(2,3,6)])))))))) (.alt (.pack [(4,5,6),(0,2,3),(2,4,6),(5,6,7),(4,6,7),(5,6,8),(4,6,8),(0,4,8)]) (.cut 3 (.alt (.tie 2 3 2) (.alt (.tie 2 3 3) (.cut 8 (.tie 2 8 2) (.pack [(4,6,7),(0,2,3)])))) (.alt (.pack [(2,5,6),(0,4,8),(0,4,7)]) (.cut 4 (.tie 2 4 3) (.pack [(0,1,2)])))))) (.alt (.pack [(3,5,6),(0,1,4),(1,3,5),(5,6,7),(3,5,7),(5,6,8),(3,5,8),(0,3,8)]) (.cut 8 (.cut 5 (.alt (.tie 5 8 2) (.alt (.tie 5 8 4) (.cut 1 (.alt (.tie 1 5 2) (.alt (.tie 1 8 3) (.cut 4 (.alt (.tie 1 4 2) (.tie 1 4 3)) (.pack [(1,5,6),(0,3,8)])))) (.pack [(4,5,6),(2,4,6)])))) (.pack [(3,7,8),(0,3,7),(0,3,8)])) (.pack [(0,1,4),(3,5,6)]))))
theorem a0283 : certify 439472 t0283 = true := by decide +kernel
#print axioms a0283
def t0284 : Ticket := .alt (.pack [(4,5,6),(5,6,7),(4,6,7),(2,3,5),(5,6,8),(0,1,4),(4,6,8),(3,5,6),(2,5,6),(1,4,7),(0,4,7),(1,4,8),(0,4,8),(5,7,8),(3,5,7),(2,5,7),(1,4,6),(0,4,6)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 7 (.alt (.tie 4 7 3) (.tie 5 7 3)) (.pack [(5,6,8)])))) (.pack [(1,7,8)])) (.pack [(3,7,8)]))
theorem a0284 : certify 448048 t0284 = true := by decide +kernel
#print axioms a0284
def t0285 : Ticket := .pack [(4,6,8),(3,5,6),(3,5,8),(4,6,7),(2,7,8)]
theorem a0285 : certify 452144 t0285 = true := by decide +kernel
#print axioms a0285
def t0286 : Ticket := .alt (.pack [(2,5,6),(4,6,8),(3,7,8),(4,6,7),(1,5,8),(0,2,3),(1,4,5),(4,7,8),(2,3,6),(4,5,6),(0,1,4),(1,5,7),(1,3,5),(1,7,8),(1,4,6),(0,7,8),(0,4,8),(0,4,7)]) (.cut 3 (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 2 3 2) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.alt (.tie 2 6 2) (.tie 2 6 3))) (.alt (.tie 3 6 2) (.alt (.tie 3 6 3) (.cut 1 (.alt (.alt (.tie 1 2 2) (.tie 1 2 3)) (.alt (.tie 1 6 2) (.tie 1 6 3))) (.pack [(0,2,3)]))))) (.alt (.pack [(4,7,8),(1,5,7),(5,7,8),(2,5,8),(1,4,5)]) (.cut 1 (.tie 1 2 2) (.pack [(0,2,3),(4,5,8)])))))) (.alt (.pack [(3,7,8),(5,6,7),(5,6,8),(6,7,8),(1,3,7)]) (.cut 4 (.alt (.tie 3 4 3) (.alt (.tie 3 4 5) (.cut 7 (.alt (.alt (.tie 3 7 2) (.tie 3 7 4)) (.alt (.tie 4 7 3) (.alt (.tie 4 7 4) (.cut 6 (.alt (.tie 4 6 3) (.alt (.tie 6 7 2) (.cut 1 (.tie 1 7 2) (.pack [(5,6,7)])))) (.pack [(1,5,7)]))))) (.pack [(2,5,6)])))) (.pack [(0,1,3)])))) (.alt (.pack [(0,1,4)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 3) (.alt (.tie 7 8 5) (.cut 6 (.alt (.tie 6 7 2) (.alt (.tie 6 8 2) (.cut 5 (.tie 5 6 2) (.pack [(1,4,6)])))) (.pack [(1,4,5),(1,5,7)])))) (.pack [(2,5,6),(0,1,4)])) (.pack [(2,5,6),(0,1,4)]))))
theorem a0286 : certify 496752 t0286 = true := by decide +kernel
#print axioms a0286
end Formal384b.Q13NineWord
