module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0956 : Ticket := .alt (.pack [(1,6,7),(0,6,7),(0,1,6),(1,3,7),(1,6,8),(0,6,8),(4,7,8),(1,3,8),(0,2,8),(3,4,8),(2,4,8),(1,3,5),(2,7,8),(3,7,8),(1,3,6),(1,7,8),(0,7,8),(0,2,5)]) (.cut 1 (.cut 0 (.alt (.tie 0 1 2) (.alt (.tie 0 1 3) (.cut 7 (.alt (.alt (.tie 0 7 3) (.tie 0 7 4)) (.alt (.tie 1 7 3) (.tie 1 7 4))) (.pack [(1,6,8),(0,6,8)])))) (.pack [(2,7,8),(2,6,7)])) (.pack [(3,7,8),(3,6,7)]))
theorem a0956 : certify 1722701 t0956 = true := by decide +kernel
#print axioms a0956
def t0957 : Ticket := .pack [(1,6,7),(0,6,7),(6,7,8),(2,4,7),(3,4,7)]
theorem a0957 : certify 1722733 t0957 = true := by decide +kernel
#print axioms a0957
def t0958 : Ticket := .pack [(6,7,8)]
theorem a0958 : certify 1723757 t0958 = true := by decide +kernel
#print axioms a0958
def t0959 : Ticket := .pack [(0,6,7),(2,4,7),(1,3,7),(3,4,7)]
theorem a0959 : certify 675151 t0959 = true := by decide +kernel
#print axioms a0959
def t0960 : Ticket := .pack [(0,6,7),(3,4,8)]
theorem a0960 : certify 675183 t0960 = true := by decide +kernel
#print axioms a0960
def t0961 : Ticket := .alt (.pack [(0,6,8),(0,6,7),(0,7,8),(2,7,8),(1,3,8),(2,4,8),(1,7,8)]) (.cut 4 (.cut 3 (.alt (.tie 3 4 3) (.cut 5 (.alt (.alt (.tie 3 5 2) (.tie 3 5 3)) (.alt (.tie 4 5 2) (.tie 4 5 3))) (.pack [(3,4,6),(2,4,8),(2,4,7),(1,3,8),(1,3,7)]))) (.pack [(0,1,5)])) (.pack [(0,2,5)]))
theorem a0961 : certify 1068367 t0961 = true := by decide +kernel
#print axioms a0961
def t0962 : Ticket := .pack [(0,7,8),(0,6,7),(3,4,6)]
theorem a0962 : certify 1068399 t0962 = true := by decide +kernel
#print axioms a0962
def t0963 : Ticket := .alt (.pack [(0,7,8),(2,4,6),(1,3,8),(1,6,8),(0,6,7),(1,3,5),(2,7,8),(0,6,8),(0,1,6),(1,3,7),(1,7,8),(1,6,7),(0,5,8),(3,4,7),(0,1,5),(3,4,8),(0,2,5)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 2 (.alt (.alt (.tie 2 4 2) (.tie 2 4 3)) (.alt (.tie 2 5 2) (.alt (.tie 2 5 3) (.cut 6 (.alt (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 2 6 4)) (.alt (.tie 2 6 5) (.tie 4 6 3))) (.alt (.alt (.tie 4 6 4) (.tie 5 6 2)) (.alt (.tie 5 6 3) (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 4 2) (.tie 1 6 5))) (.alt (.pack [(0,7,8),(2,7,8)]) (.cut 0 (.tie 0 5 3) (.pack [(2,7,8)]))))))) (.alt (.pack [(1,7,8),(2,4,5)]) (.cut 1 (.alt (.alt (.tie 1 2 2) (.tie 1 4 2)) (.alt (.tie 1 5 2) (.cut 3 (.alt (.tie 2 3 2) (.tie 3 4 4)) (.pack [(2,4,5)])))) (.alt (.pack [(0,7,8),(2,7,8)]) (.cut 3 (.alt (.tie 2 3 2) (.tie 3 4 4)) (.pack [(2,4,5)]))))))))) (.alt (.pack [(1,6,8),(0,6,7),(0,7,8),(0,6,8),(0,5,8),(1,6,7)]) (.cut 1 (.alt (.tie 1 4 2) (.tie 1 5 2)) (.pack [(3,4,5)])))))) (.alt (.pack [(1,3,5),(0,2,5),(2,7,8),(1,6,8),(1,6,7)]) (.cut 1 (.alt (.tie 1 5 2) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.alt (.tie 1 3 2) (.tie 3 5 3))) (.alt (.pack [(1,7,8)]) (.cut 0 (.alt (.tie 0 5 3) (.cut 6 (.alt (.tie 0 6 4) (.tie 5 6 3)) (.pack [(2,4,5)]))) (.alt (.pack [(1,6,7),(1,7,8)]) (.cut 2 (.tie 1 2 2) (.pack [(1,7,8)]))))))) (.pack [(0,7,8),(2,6,8)]))))) (.alt (.pack [(1,3,8),(1,3,7),(2,4,6),(0,1,6),(3,4,8)]) (.cut 6 (.cut 4 (.alt (.tie 4 6 2) (.cut 2 (.tie 2 4 3) (.alt (.pack [(0,6,8)]) (.cut 7 (.tie 4 7 3) (.pack [(1,6,8)]))))) (.pack [(1,3,5),(0,3,7)])) (.pack [(2,4,7),(2,4,8),(1,7,8)]))))
theorem a0963 : certify 1182031 t0963 = true := by decide +kernel
#print axioms a0963
end Formal384b.Q13NineWord
