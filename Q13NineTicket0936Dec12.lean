module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0936 : Ticket := .alt (.pack [(2,7,8),(3,4,6),(0,6,8),(0,6,7),(1,7,8),(2,4,5),(1,3,5),(2,4,8),(0,2,8),(0,2,7),(0,1,7),(0,7,8),(0,1,8),(0,2,6),(0,1,6),(1,3,8),(4,7,8),(3,7,8),(2,4,7),(1,3,7),(0,2,5),(0,1,5)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 5 2)) (.alt (.tie 0 5 3) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 0 4 2)) (.alt (.tie 4 5 2) (.tie 4 5 3))) (.alt (.pack [(2,7,8),(3,6,8)]) (.cut 3 (.alt (.tie 0 3 2) (.tie 3 5 3)) (.pack [(4,6,8),(4,7,8)])))))) (.alt (.pack [(2,7,8),(1,7,8),(2,4,5),(1,3,5)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 4 5 2) (.cut 3 (.alt (.tie 3 4 2) (.tie 3 5 2)) (.pack [(2,4,5)])))) (.alt (.pack [(1,3,5)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 4) (.tie 7 8 5)) (.pack [(2,4,5),(1,3,5)])) (.pack [(2,4,5),(1,3,5)]))))))) (.alt (.pack [(3,4,6),(2,4,8),(1,3,8),(0,2,7),(0,1,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 6 2)) (.alt (.tie 4 6 3) (.cut 3 (.alt (.alt (.tie 3 4 2) (.tie 3 6 2)) (.alt (.tie 3 6 3) (.cut 0 (.alt (.tie 0 3 2) (.tie 0 4 2)) (.pack [(2,7,8),(1,7,8)])))) (.alt (.pack [(1,7,8),(4,6,8),(0,1,7)]) (.cut 0 (.tie 0 4 2) (.pack [(4,6,7)])))))) (.alt (.pack [(2,7,8),(0,6,7),(0,2,7)]) (.cut 7 (.alt (.tie 6 7 2) (.alt (.tie 6 7 4) (.cut 0 (.alt (.tie 0 6 2) (.alt (.tie 0 7 2) (.cut 3 (.tie 0 3 2) (.pack [(4,6,8)])))) (.pack [(2,7,8)])))) (.pack [(0,2,6),(3,4,6)]))))) (.alt (.pack [(0,7,8),(0,2,7),(0,1,7),(0,2,8),(0,1,8),(3,4,8),(3,4,7)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(0,6,8)])) (.pack [(3,4,6)]))))))
theorem a0936 : certify 1068364 t0936 = true := by decide +kernel
#print axioms a0936
def t0937 : Ticket := .alt (.pack [(6,7,8),(0,6,8),(0,6,7),(0,2,8),(0,2,7),(1,7,8),(0,7,8),(2,7,8),(0,1,7),(0,1,8),(4,6,7),(3,6,7),(4,6,8),(3,6,8),(2,4,5),(1,3,5)]) (.cut 5 (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.cap 0 [(3,1,0)]) (.tie 3 4 2)) (.alt (.tie 3 5 2) (.tie 3 5 3))) (.alt (.pack [(4,6,8),(4,6,7)]) (.cut 2 (.tie 2 5 3) (.pack [(0,7,8)])))))) (.alt (.pack [(2,7,8),(2,6,8),(2,6,7)]) (.cut 1 (.alt (.tie 1 5 2) (.alt (.tie 1 5 3) (.cut 3 (.tie 3 5 2) (.pack [(4,6,7)])))) (.pack [(0,2,5)])))) (.pack [(2,4,8),(0,1,7),(0,2,7)]))
theorem a0937 : certify 1068396 t0937 = true := by decide +kernel
#print axioms a0937
def t0938 : Ticket := .alt (.pack [(6,7,8),(2,4,6),(1,6,7),(1,6,8),(0,1,6),(4,6,7),(4,6,8),(3,7,8),(0,2,7),(0,2,8),(0,2,5),(4,7,8),(3,4,5),(1,3,5)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 3 (.alt (.tie 3 5 2) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 3 4 2) (.tie 3 4 3))) (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 1 (.alt (.alt (.tie 1 3 2) (.tie 1 4 2)) (.alt (.tie 1 5 2) (.tie 1 5 3))) (.pack [(0,6,8),(6,7,8)]))))) (.alt (.pack [(2,6,8),(3,7,8),(2,6,7)]) (.cut 1 (.alt (.tie 1 3 2) (.tie 1 5 3)) (.pack [(0,2,5)]))))) (.alt (.pack [(4,6,8),(4,6,7),(1,7,8),(1,6,8)]) (.cut 4 (.tie 4 5 2) (.pack [(2,7,8)]))))) (.alt (.pack [(2,4,6),(0,1,6),(3,4,8)]) (.cut 6 (.cut 7 (.alt (.alt (.tie 6 7 2) (.tie 6 7 4)) (.alt (.tie 6 7 5) (.cut 4 (.alt (.tie 4 6 2) (.tie 4 7 2)) (.pack [(1,6,7),(2,6,7)])))) (.alt (.pack [(2,4,6),(0,2,8),(4,6,8),(1,6,8)]) (.cut 4 (.tie 4 6 2) (.pack [(2,6,7)])))) (.pack [(2,4,7),(0,1,7),(3,7,8),(2,4,8),(1,3,7)]))))
theorem a0938 : certify 1198444 t0938 = true := by decide +kernel
#print axioms a0938
def t0939 : Ticket := .pack [(6,7,8),(0,1,6),(1,6,7),(0,6,7),(4,6,7)]
theorem a0939 : certify 1199468 t0939 = true := by decide +kernel
#print axioms a0939
def t0940 : Ticket := .pack [(6,7,8)]
theorem a0940 : certify 1723756 t0940 = true := by decide +kernel
#print axioms a0940
def t0941 : Ticket := .alt (.pack [(3,4,8),(1,6,8),(0,2,8),(2,4,8),(1,3,8),(0,6,8),(3,4,7),(1,6,7),(0,2,7),(2,3,4),(1,3,4),(6,7,8),(4,7,8),(3,7,8),(2,7,8),(1,7,8),(0,7,8)]) (.cut 6 (.cut 4 (.alt (.tie 4 6 3) (.alt (.tie 4 6 4) (.tie 4 6 5))) (.pack [(2,3,8),(2,3,7)])) (.pack [(0,1,8),(0,1,7)]))
theorem a0941 : certify 674125 t0941 = true := by decide +kernel
#print axioms a0941
def t0942 : Ticket := .alt (.pack [(1,6,7),(0,2,7),(3,4,7),(0,6,8),(1,6,8),(6,7,8),(0,2,8),(0,7,8),(0,6,7),(2,6,8),(2,6,7)]) (.cut 8 (.cut 7 (.cut 4 (.alt (.tie 4 7 2) (.cut 3 (.tie 3 7 2) (.pack [(4,6,7)]))) (.pack [(0,2,5)])) (.pack [(3,4,8)])) (.pack [(3,4,7)]))
theorem a0942 : certify 674157 t0942 = true := by decide +kernel
#print axioms a0942
def t0943 : Ticket := .pack [(6,7,8),(1,6,7),(2,6,7)]
theorem a0943 : certify 675181 t0943 = true := by decide +kernel
#print axioms a0943
end Formal384b.Q13NineWord
