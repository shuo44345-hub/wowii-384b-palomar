module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0853 : Ticket := .alt (.pack [(3,7,8),(1,4,6),(1,6,7),(1,6,8),(6,7,8),(2,7,8),(1,7,8),(0,3,7),(0,6,7),(0,7,8),(0,3,8),(0,6,8)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 0 (.alt (.tie 0 4 2) (.alt (.tie 0 5 3) (.cut 3 (.tie 3 5 2) (.pack [(2,7,8)])))) (.alt (.pack [(3,7,8),(2,7,8)]) (.cut 3 (.tie 3 5 2) (.pack [(2,7,8)])))))) (.pack [(1,6,7)])) (.pack [(1,4,6),(0,3,7)]))
theorem a0853 : certify 1198313 t0853 = true := by decide +kernel
#print axioms a0853
def t0854 : Ticket := .alt (.pack [(1,7,8),(6,7,8),(1,4,6),(3,7,8),(2,7,8),(0,6,7),(0,6,8),(1,6,7),(3,4,6),(1,6,8),(2,4,6)]) (.cut 4 (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 4 2)) (.alt (.tie 0 4 3) (.cut 6 (.alt (.tie 4 6 3) (.cut 5 (.tie 4 5 3) (.pack [(1,4,6)]))) (.alt (.pack [(3,7,8),(2,7,8)]) (.cut 5 (.tie 4 5 3) (.pack [(1,4,6)])))))) (.alt (.pack [(3,4,6),(3,7,8),(2,7,8),(2,4,6)]) (.cut 1 (.alt (.tie 1 4 3) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 4 5 2) (.tie 4 5 3))) (.alt (.pack [(3,4,6),(2,4,6)]) (.cut 7 (.tie 1 7 4) (.pack [(1,4,6)]))))) (.alt (.pack [(3,7,8),(2,7,8),(6,7,8)]) (.cut 3 (.tie 3 4 3) (.pack [(2,4,5)])))))) (.pack [(1,6,7),(1,6,8),(0,3,6),(1,2,8),(1,3,8)]))
theorem a0854 : certify 1199305 t0854 = true := by decide +kernel
#print axioms a0854
def t0855 : Ticket := .alt (.pack [(6,7,8),(0,6,7),(3,7,8),(2,7,8),(3,4,6),(2,4,6)]) (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(3,6,7)])) (.pack [(1,4,6)]))
theorem a0855 : certify 1199337 t0855 = true := by decide +kernel
#print axioms a0855
end Formal384b.Q13NineWord
