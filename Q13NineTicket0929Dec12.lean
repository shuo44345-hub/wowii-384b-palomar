module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0929 : Ticket := .alt (.pack [(3,7,8),(0,4,6),(0,1,6),(2,7,8),(6,7,8),(0,7,8),(5,7,8),(0,6,7),(0,6,8)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 4 2) (.tie 1 4 3))) (.alt (.pack [(0,4,6),(3,4,6),(0,3,4)]) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 4 6 2)) (.alt (.tie 4 6 3) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 6 2) (.tie 0 6 3))) (.alt (.pack [(6,7,8)]) (.cut 3 (.tie 3 6 2) (.pack [(2,7,8)])))))) (.alt (.pack [(0,7,8)]) (.cut 3 (.alt (.tie 3 4 2) (.cut 2 (.tie 2 3 2) (.pack [(3,7,8)]))) (.pack [(2,7,8)]))))))) (.alt (.pack [(0,1,6),(0,6,7),(1,3,6),(0,1,3),(0,6,8)]) (.cut 1 (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 1 6 2)) (.alt (.tie 1 6 3) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 6 2) (.tie 0 6 3))) (.alt (.pack [(6,7,8)]) (.cut 3 (.tie 3 6 2) (.pack [(2,7,8)])))))) (.alt (.pack [(0,7,8)]) (.cut 3 (.alt (.tie 1 3 2) (.cut 2 (.tie 2 3 2) (.pack [(3,7,8)]))) (.pack [(2,7,8)])))) (.alt (.pack [(0,6,7),(0,6,8)]) (.cut 8 (.cut 7 (.tie 7 8 4) (.pack [(3,6,8)])) (.pack [(3,6,7)]))))))
theorem a0929 : certify 1198358 t0929 = true := by decide +kernel
#print axioms a0929
def t0930 : Ticket := .alt (.pack [(6,7,8),(0,7,8),(3,7,8),(2,7,8),(5,6,8),(0,4,6),(0,1,6),(3,4,6),(1,3,6)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 4 2) (.tie 1 4 3))) (.alt (.pack [(0,4,6),(3,4,6),(2,4,6)]) (.cut 5 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.tie 3 4 3) (.alt (.tie 3 5 3) (.cut 2 (.alt (.alt (.tie 2 3 6) (.tie 2 4 3)) (.alt (.tie 2 5 3) (.cut 6 (.alt (.tie 2 6 4) (.tie 3 6 4)) (.pack [(0,7,8)])))) (.pack [(3,4,5)])))) (.pack [(2,4,5)])))) (.alt (.pack [(3,4,6),(2,4,6),(0,3,4),(0,2,4)]) (.cut 3 (.tie 3 4 3) (.pack [(2,4,5)]))))))) (.alt (.pack [(0,1,6),(1,3,6),(3,6,7),(1,2,6),(3,6,8),(3,5,7)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 3) (.alt (.tie 2 3 6) (.cut 5 (.alt (.tie 2 5 3) (.alt (.tie 3 5 3) (.cut 1 (.alt (.alt (.tie 1 2 3) (.tie 1 3 3)) (.alt (.tie 1 5 2) (.cut 6 (.alt (.tie 2 6 4) (.tie 3 6 4)) (.pack [(0,7,8)])))) (.pack [(3,6,7),(2,6,8)])))) (.pack [(1,3,6),(1,2,6)])))) (.pack [(1,3,5)])) (.pack [(1,2,5)]))))
theorem a0930 : certify 1198390 t0930 = true := by decide +kernel
#print axioms a0930
def t0931 : Ticket := .alt (.pack [(3,7,8),(0,4,6),(0,6,8),(0,6,7),(6,7,8),(2,7,8),(5,7,8),(3,4,6),(0,1,8),(0,1,7),(1,3,7)]) (.cut 7 (.cut 6 (.alt (.alt (.tie 6 7 3) (.tie 6 7 4)) (.alt (.tie 6 7 5) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 6 2)) (.alt (.tie 4 6 3) (.alt (.tie 4 7 2) (.cut 0 (.alt (.tie 0 4 3) (.tie 0 6 3)) (.pack [(6,7,8)]))))) (.alt (.pack [(0,6,7)]) (.cut 0 (.tie 0 7 4) (.pack [(6,7,8)])))))) (.alt (.pack [(0,1,7),(0,7,8)]) (.cut 0 (.tie 0 7 4) (.pack [(6,7,8)])))) (.pack [(0,4,6)]))
theorem a0931 : certify 1199382 t0931 = true := by decide +kernel
#print axioms a0931
def t0932 : Ticket := .pack [(6,7,8),(0,4,6),(0,7,8),(3,4,6),(0,1,8)]
theorem a0932 : certify 1199414 t0932 = true := by decide +kernel
#print axioms a0932
def t0933 : Ticket := .alt (.pack [(0,4,6),(3,7,8),(0,6,7),(2,7,8),(5,7,8),(1,3,7),(1,6,7),(0,1,7),(1,7,8)]) (.cut 7 (.cut 4 (.alt (.tie 4 7 2) (.cut 6 (.alt (.alt (.tie 4 6 2) (.tie 4 6 3)) (.alt (.tie 6 7 3) (.alt (.tie 6 7 4) (.cut 0 (.alt (.tie 0 6 2) (.alt (.tie 0 6 3) (.tie 0 6 4))) (.pack [(6,7,8)]))))) (.pack [(0,7,8)]))) (.pack [(0,6,7)])) (.pack [(0,4,6)]))
theorem a0933 : certify 1199383 t0933 = true := by decide +kernel
#print axioms a0933
def t0934 : Ticket := .pack [(6,7,8),(1,6,7),(0,4,6),(3,4,6)]
theorem a0934 : certify 1199415 t0934 = true := by decide +kernel
#print axioms a0934
def t0935 : Ticket := .pack [(6,7,8),(4,6,7),(1,3,7),(0,6,7),(3,4,8),(2,4,8),(0,2,8),(0,1,8)]
theorem a0935 : certify 675180 t0935 = true := by decide +kernel
#print axioms a0935
end Formal384b.Q13NineWord
