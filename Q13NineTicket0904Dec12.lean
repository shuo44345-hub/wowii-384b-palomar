module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0904 : Ticket := .pack [(0,6,7),(3,4,8)]
theorem a0904 : certify 675119 t0904 = true := by decide +kernel
#print axioms a0904
def t0905 : Ticket := .pack [(0,7,8)]
theorem a0905 : certify 1050895 t0905 = true := by decide +kernel
#print axioms a0905
def t0906 : Ticket := .pack [(0,7,8)]
theorem a0906 : certify 1050927 t0906 = true := by decide +kernel
#print axioms a0906
def t0907 : Ticket := .alt (.pack [(0,7,8),(0,6,7),(1,3,8),(0,6,8),(1,3,7),(1,2,8),(1,2,7),(0,5,8),(0,1,8),(0,1,7),(1,7,8)]) (.cut 6 (.cut 4 (.alt (.tie 4 6 2) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.tie 3 4 3)) (.alt (.tie 3 6 2) (.cut 2 (.alt (.tie 2 3 3) (.alt (.tie 2 4 3) (.tie 2 6 2))) (.pack [(1,7,8),(3,4,6)])))) (.alt (.pack [(2,4,6),(1,7,8),(0,6,8),(0,6,7)]) (.cut 2 (.alt (.tie 2 4 3) (.tie 2 6 2)) (.pack [(1,7,8)]))))) (.alt (.pack [(0,6,7),(0,6,8),(0,5,8),(3,6,8),(2,6,8),(0,3,6),(0,2,6),(1,3,8),(1,3,7),(3,6,7),(2,6,7),(1,2,7)]) (.cut 3 (.alt (.tie 3 6 2) (.cut 7 (.tie 3 7 3) (.pack [(0,6,8)]))) (.pack [(1,2,5)])))) (.pack [(0,7,8)]))
theorem a0907 : certify 1051919 t0907 = true := by decide +kernel
#print axioms a0907
def t0908 : Ticket := .alt (.pack [(0,7,8),(0,6,7)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(0,6,8)])) (.pack [(0,6,7)]))
theorem a0908 : certify 1051951 t0908 = true := by decide +kernel
#print axioms a0908
def t0909 : Ticket := .alt (.pack [(0,7,8),(3,4,6),(0,6,7),(0,6,8),(1,2,8),(0,2,7),(0,1,7),(0,5,8),(0,5,7),(2,4,8),(1,3,8),(2,4,7),(1,3,7)]) (.cut 6 (.cut 4 (.alt (.tie 4 6 2) (.alt (.tie 4 6 3) (.cut 3 (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 3 6 2) (.alt (.tie 3 6 3) (.cut 7 (.alt (.tie 3 7 4) (.tie 4 7 4)) (.pack [(0,6,8)]))))) (.alt (.pack [(1,7,8),(0,6,8),(0,6,7),(0,5,8)]) (.cut 5 (.tie 5 6 2) (.pack [(2,4,8)])))))) (.alt (.pack [(2,7,8),(0,6,7),(0,6,8),(0,5,8),(0,5,7)]) (.cut 5 (.tie 5 6 2) (.pack [(1,3,8),(1,3,7)])))) (.pack [(0,7,8)]))
theorem a0909 : certify 1068303 t0909 = true := by decide +kernel
#print axioms a0909
def t0910 : Ticket := .pack [(0,7,8),(0,6,7),(3,4,6)]
theorem a0910 : certify 1068335 t0910 = true := by decide +kernel
#print axioms a0910
def t0911 : Ticket := .alt (.pack [(0,6,7),(0,6,8),(0,7,8),(0,4,6),(0,1,6),(3,4,8),(3,4,7),(1,2,7),(0,5,8),(1,2,8),(4,6,8),(1,6,8),(4,6,7),(1,6,7),(2,4,7),(1,3,7)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 7 (.alt (.tie 5 7 2) (.cut 0 (.alt (.tie 0 5 2) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 0 4 4) (.tie 4 5 2))) (.alt (.tie 4 7 3) (.alt (.tie 4 7 4) (.cut 1 (.alt (.tie 1 4 2) (.tie 1 7 4)) (.alt (.pack [(0,6,8),(0,6,7)]) (.cut 6 (.tie 4 6 3) (.pack [(0,7,8)]))))))) (.alt (.pack [(0,6,7),(0,6,8)]) (.cut 6 (.alt (.tie 5 6 2) (.alt (.tie 6 7 3) (.cut 1 (.tie 1 6 3) (.pack [(3,7,8)])))) (.pack [(0,7,8)]))))) (.alt (.pack [(4,6,7),(1,6,7),(4,6,8),(3,7,8),(2,7,8),(1,6,8)]) (.cut 4 (.cut 1 (.tie 1 4 2) (.pack [(0,6,8),(0,6,7)])) (.pack [(0,6,8),(0,6,7)]))))) (.alt (.pack [(0,6,8)]) (.cut 4 (.alt (.tie 4 5 2) (.cut 1 (.alt (.tie 1 4 2) (.tie 1 5 2)) (.pack [(0,6,8),(0,6,7)]))) (.alt (.pack [(0,6,8),(0,6,7)]) (.cut 6 (.tie 5 6 2) (.pack [(0,7,8)]))))))) (.alt (.pack [(0,3,8),(0,4,6),(0,1,6),(0,3,7)]) (.cut 6 (.cut 7 (.alt (.alt (.tie 6 7 2) (.tie 6 7 3)) (.alt (.tie 6 7 4) (.cut 0 (.alt (.tie 0 6 2) (.alt (.tie 0 7 2) (.cut 4 (.alt (.tie 4 6 3) (.alt (.tie 4 7 3) (.cut 1 (.tie 1 7 3) (.pack [(3,7,8)])))) (.alt (.pack [(1,3,6)]) (.cut 1 (.tie 1 7 3) (.pack [(3,7,8)])))))) (.pack [(4,6,7),(1,6,7),(4,6,8),(1,6,8)])))) (.alt (.pack [(0,6,8),(0,4,6)]) (.cut 0 (.tie 0 6 2) (.pack [(4,6,8),(1,6,8)])))) (.pack [(0,7,8)]))))
theorem a0911 : certify 1198351 t0911 = true := by decide +kernel
#print axioms a0911
end Formal384b.Q13NineWord
