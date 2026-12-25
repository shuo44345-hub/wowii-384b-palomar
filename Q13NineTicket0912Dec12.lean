module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0912 : Ticket := .alt (.pack [(0,7,8),(0,6,7),(0,5,7)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(4,6,8)])) (.pack [(4,6,7)]))
theorem a0912 : certify 1198383 t0912 = true := by decide +kernel
#print axioms a0912
def t0913 : Ticket := .alt (.pack [(0,6,7),(3,4,6),(0,6,8),(0,2,8),(1,7,8),(2,4,6),(0,7,8),(0,2,7),(3,4,7),(0,5,8),(3,4,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.tie 6 7 4))) (.pack [(0,7,8)])) (.pack [(0,6,8)]))
theorem a0913 : certify 1199375 t0913 = true := by decide +kernel
#print axioms a0913
def t0914 : Ticket := .pack [(0,7,8),(1,3,7),(0,6,8)]
theorem a0914 : certify 1199407 t0914 = true := by decide +kernel
#print axioms a0914
def t0915 : Ticket := .pack [(0,6,7),(3,4,6),(1,2,6)]
theorem a0915 : certify 1723663 t0915 = true := by decide +kernel
#print axioms a0915
def t0916 : Ticket := .pack [(6,7,8)]
theorem a0916 : certify 1723695 t0916 = true := by decide +kernel
#print axioms a0916
def t0917 : Ticket := .alt (.pack [(6,7,8),(1,7,8),(5,7,8),(4,7,8),(0,7,8),(3,4,5),(1,2,5),(1,6,8),(0,4,7),(0,6,8),(1,3,6),(0,2,6),(4,5,7),(0,4,8),(0,3,4),(2,4,5),(1,5,7),(1,3,5),(1,2,6),(0,3,6),(0,2,4),(4,5,8),(1,5,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 2 3 2) (.tie 2 3 3))) (.alt (.pack [(3,4,5),(1,3,5),(1,3,6),(0,3,6),(0,3,4)]) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 3 6 2)) (.alt (.tie 3 6 3) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.tie 5 6 2))) (.alt (.pack [(1,7,8),(4,7,8),(1,3,6)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.tie 0 6 2)) (.alt (.pack [(4,7,8),(1,3,6)]) (.cut 7 (.tie 3 7 3) (.pack [(3,4,5)])))))))) (.alt (.pack [(1,7,8),(0,7,8),(1,3,5),(0,3,4)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 3 5 2) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.pack [(0,7,8),(1,3,5)]) (.cut 7 (.tie 3 7 3) (.pack [(1,3,5)])))))) (.alt (.pack [(1,7,8),(0,3,4)]) (.cut 7 (.alt (.tie 3 7 2) (.tie 3 7 3)) (.alt (.pack [(0,3,4),(1,3,6),(3,4,5)]) (.cut 8 (.tie 3 8 3) (.pack [(3,4,5)]))))))))))) (.alt (.pack [(2,4,5),(1,2,5),(4,5,7),(1,2,6),(4,5,8),(0,2,6),(1,5,7),(0,2,4),(1,6,8),(1,6,7),(1,5,8)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 2 6 2)) (.alt (.tie 2 6 3) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 2 5 2)) (.alt (.tie 2 5 3) (.tie 5 6 2))) (.alt (.pack [(1,7,8),(4,7,8),(1,2,6)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.tie 0 6 2)) (.alt (.pack [(4,7,8),(1,2,6)]) (.cut 7 (.tie 2 7 3) (.pack [(2,4,5)])))))))) (.alt (.pack [(1,7,8),(0,7,8),(1,2,5),(0,2,4)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 2 5 2) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.pack [(0,7,8),(1,2,5)]) (.cut 7 (.tie 2 7 3) (.pack [(1,2,5)])))))) (.alt (.pack [(1,7,8),(0,2,4)]) (.cut 7 (.alt (.tie 2 7 2) (.tie 2 7 3)) (.alt (.pack [(0,2,4),(1,2,6),(2,4,5)]) (.cut 8 (.tie 2 8 3) (.pack [(2,4,5)]))))))))) (.alt (.pack [(4,5,7),(4,5,8),(1,6,8),(0,4,7),(1,5,7),(0,6,8),(1,6,7),(1,5,8)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 1 (.alt (.alt (.cap 0 [(1,1,0)]) (.tie 1 6 2)) (.alt (.tie 1 6 3) (.cut 4 (.alt (.tie 1 4 2) (.tie 4 6 2)) (.pack [(5,7,8),(0,7,8)])))) (.alt (.pack [(6,7,8),(5,7,8),(3,4,5),(2,4,5),(0,3,6),(0,2,6)]) (.cut 4 (.alt (.tie 4 6 2) (.cut 5 (.tie 4 5 2) (.pack [(1,7,8)]))) (.pack [(5,7,8),(0,3,6),(0,2,6)]))))) (.alt (.pack [(1,7,8),(0,7,8),(1,3,5),(1,2,5),(0,3,4),(0,2,4)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 4 (.tie 4 5 2) (.pack [(0,7,8),(1,3,5),(1,2,5)]))) (.alt (.pack [(1,7,8),(0,3,4),(0,2,4)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(4,5,8)])) (.pack [(4,5,7)]))))))))))
theorem a0917 : certify 1575185 t0917 = true := by decide +kernel
#print axioms a0917
def t0918 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(4,7,8),(1,6,7),(1,7,8),(1,6,8),(0,3,6),(0,6,8),(0,2,6),(3,4,5),(2,4,5),(1,3,6),(1,3,5),(1,2,6),(1,2,5)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 1 (.tie 1 4 2) (.pack [(6,7,8)]))) (.alt (.pack [(0,7,8)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.alt (.tie 2 3 2) (.tie 2 3 3))) (.alt (.pack [(0,3,6),(3,4,5),(1,3,5)]) (.cut 7 (.alt (.tie 3 7 2) (.alt (.tie 3 7 3) (.cut 6 (.alt (.tie 3 6 3) (.tie 6 7 3)) (.pack [(1,7,8)])))) (.pack [(0,3,6)]))))) (.alt (.pack [(0,2,6),(2,4,5),(1,6,7),(1,2,5)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.cut 2 (.alt (.tie 2 6 3) (.tie 2 7 3)) (.pack [(4,5,8)])))) (.pack [(1,7,8)])) (.pack [(0,2,6)]))))))
theorem a0918 : certify 1575217 t0918 = true := by decide +kernel
#print axioms a0918
end Formal384b.Q13NineWord
