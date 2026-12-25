module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0972 : Ticket := .pack [(0,7,8),(0,6,7),(2,6,7),(1,6,7),(3,4,8),(2,7,8),(2,6,8),(1,7,8),(1,6,8)]
theorem a0972 : certify 1706351 t0972 = true := by decide +kernel
#print axioms a0972
def t0973 : Ticket := .alt (.pack [(0,6,7),(0,6,8),(2,4,6),(2,6,7),(2,6,8),(1,7,8),(0,7,8),(2,7,8),(1,3,7)]) (.cut 5 (.cut 2 (.alt (.tie 2 5 2) (.cut 4 (.alt (.tie 2 4 2) (.cut 0 (.alt (.tie 0 5 3) (.cut 3 (.tie 0 3 5) (.pack [(0,1,5)]))) (.pack [(2,6,8),(2,6,7)]))) (.pack [(1,3,5)]))) (.pack [(0,6,8)])) (.pack [(1,3,6)]))
theorem a0973 : certify 1707343 t0973 = true := by decide +kernel
#print axioms a0973
def t0974 : Ticket := .pack [(2,6,7),(1,6,7),(6,7,8)]
theorem a0974 : certify 1707375 t0974 = true := by decide +kernel
#print axioms a0974
def t0975 : Ticket := .pack [(0,6,7),(3,4,8),(3,4,7)]
theorem a0975 : certify 1723727 t0975 = true := by decide +kernel
#print axioms a0975
def t0976 : Ticket := .pack [(6,7,8)]
theorem a0976 : certify 1723759 t0976 = true := by decide +kernel
#print axioms a0976
def t0977 : Ticket := .alt (.pack [(2,7,8),(0,1,6),(6,7,8),(3,7,8),(0,4,6),(0,7,8),(2,4,6),(0,2,4),(1,3,5),(5,7,8)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.alt (.tie 1 4 3) (.cut 6 (.alt (.alt (.tie 1 6 3) (.alt (.tie 1 6 4) (.tie 1 6 5))) (.alt (.tie 4 6 2) (.alt (.tie 4 6 3) (.cut 0 (.alt (.tie 0 4 3) (.alt (.tie 0 6 2) (.tie 0 6 4))) (.pack [(6,7,8),(2,4,6)]))))) (.alt (.pack [(0,7,8),(0,2,4)]) (.cut 5 (.alt (.tie 4 5 2) (.cut 3 (.tie 3 5 2) (.pack [(6,7,8)]))) (.pack [(3,7,8)])))))) (.alt (.pack [(0,4,6),(3,7,8)]) (.cut 6 (.tie 4 6 2) (.pack [(0,7,8)])))) (.alt (.pack [(0,1,6),(2,5,8)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 4) (.cut 6 (.cut 1 (.tie 1 6 2) (.pack [(3,5,8)])) (.pack [(0,2,8)]))) (.pack [(1,3,5)])) (.pack [(0,1,6)]))))
theorem a0977 : certify 1198422 t0977 = true := by decide +kernel
#print axioms a0977
def t0978 : Ticket := .alt (.pack [(6,7,8),(2,7,8),(0,1,8),(0,1,7),(3,7,8),(0,7,8),(1,6,8),(0,1,6),(1,6,7),(1,3,5),(2,4,6)]) (.cut 4 (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.tie 1 4 2)) (.alt (.tie 1 4 3) (.cut 3 (.alt (.tie 3 4 3) (.cut 6 (.alt (.tie 1 6 4) (.cut 5 (.alt (.tie 3 5 3) (.cut 0 (.tie 0 6 4) (.pack [(6,7,8)]))) (.pack [(2,4,6)]))) (.alt (.pack [(0,7,8)]) (.cut 5 (.tie 3 5 3) (.pack [(3,7,8)]))))) (.pack [(2,4,5)])))) (.alt (.pack [(0,4,6),(3,4,6)]) (.cut 3 (.alt (.tie 3 4 3) (.cut 2 (.alt (.tie 2 3 5) (.alt (.tie 2 4 3) (.cut 6 (.alt (.tie 2 6 4) (.cut 0 (.tie 0 6 4) (.pack [(6,7,8)]))) (.pack [(0,7,8)])))) (.pack [(3,4,5)]))) (.pack [(2,4,5)])))) (.pack [(0,1,6),(2,5,7)]))
theorem a0978 : certify 1198454 t0978 = true := by decide +kernel
#print axioms a0978
def t0979 : Ticket := .alt (.pack [(0,4,6),(2,7,8),(1,3,5),(1,3,7),(1,3,8),(6,7,8)]) (.cut 6 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.tie 5 6 2)) (.alt (.pack [(1,3,8),(1,3,7)]) (.cut 0 (.alt (.tie 0 6 2) (.cut 4 (.alt (.tie 0 4 3) (.tie 4 6 2)) (.pack [(2,5,7)]))) (.pack [(6,7,8),(3,4,6)])))) (.pack [(2,7,8),(3,7,8),(0,2,4)]))
theorem a0979 : certify 1199446 t0979 = true := by decide +kernel
#print axioms a0979
end Formal384b.Q13NineWord
