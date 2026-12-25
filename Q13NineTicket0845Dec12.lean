module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0845 : Ticket := .pack [(6,7,8),(1,6,7),(0,3,8)]
theorem a0845 : certify 675049 t0845 = true := by decide +kernel
#print axioms a0845
def t0846 : Ticket := .pack [(1,7,8)]
theorem a0846 : certify 1051849 t0846 = true := by decide +kernel
#print axioms a0846
def t0847 : Ticket := .pack [(1,7,8)]
theorem a0847 : certify 1051881 t0847 = true := by decide +kernel
#print axioms a0847
def t0848 : Ticket := .alt (.pack [(2,7,8),(1,7,8),(1,6,7),(0,2,7),(1,6,8),(0,2,8),(1,2,8),(0,3,6),(1,2,7),(1,4,6),(3,4,6)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.tie 0 6 2)) (.alt (.pack [(2,7,8)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.tie 5 6 2)) (.alt (.pack [(1,2,8),(0,2,8),(1,2,7),(0,2,7)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(1,6,8)])) (.pack [(0,3,6)]))))))) (.alt (.pack [(1,7,8)]) (.cut 3 (.cut 0 (.alt (.tie 0 3 2) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.tie 0 4 2)) (.alt (.pack [(1,2,8),(1,6,8),(1,2,7)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(0,2,8)])) (.pack [(1,6,7)]))))) (.pack [(2,7,8)])) (.pack [(1,4,6)]))))
theorem a0848 : certify 1067209 t0848 = true := by decide +kernel
#print axioms a0848
def t0849 : Ticket := .alt (.pack [(2,7,8),(1,7,8),(1,6,7),(0,2,7),(1,6,8),(0,2,8),(3,6,8),(1,2,8),(3,6,7),(0,3,8),(0,3,7),(6,7,8),(1,2,7),(0,7,8),(1,4,6),(0,6,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 0 (.alt (.alt (.cap 0 [(0,1,0)]) (.tie 0 6 2)) (.alt (.tie 0 6 3) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 0 5 2) (.tie 5 6 2))) (.alt (.pack [(0,2,7),(0,2,8)]) (.cut 4 (.tie 4 6 2) (.pack [(3,6,8),(2,6,8)])))))) (.alt (.pack [(2,7,8)]) (.cut 5 (.tie 5 6 2) (.pack [(1,2,8),(1,2,7)]))))) (.alt (.pack [(1,7,8)]) (.cut 4 (.cut 0 (.tie 0 4 2) (.pack [(2,7,8)])) (.pack [(3,6,8),(3,6,7)]))))
theorem a0849 : certify 1067241 t0849 = true := by decide +kernel
#print axioms a0849
def t0850 : Ticket := .alt (.pack [(1,7,8),(2,7,8),(1,6,8),(0,2,8),(0,2,7),(1,6,7)]) (.cut 5 (.cut 2 (.alt (.tie 2 5 2) (.cut 4 (.alt (.tie 2 4 2) (.tie 4 5 3)) (.alt (.pack [(1,6,8)]) (.cut 3 (.tie 2 3 2) (.pack [(1,6,8),(1,6,7)]))))) (.pack [(1,7,8)])) (.pack [(0,2,7),(0,2,8),(1,4,6)]))
theorem a0850 : certify 1068233 t0850 = true := by decide +kernel
#print axioms a0850
def t0851 : Ticket := .alt (.pack [(1,7,8),(0,2,8),(0,2,7),(2,7,8),(1,6,7),(3,4,6),(3,6,7),(1,6,8)]) (.cut 4 (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 2 (.alt (.tie 2 4 2) (.tie 2 5 2)) (.pack [(1,7,8)])))) (.alt (.pack [(3,4,6)]) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 6 (.alt (.tie 3 6 2) (.tie 4 6 2)) (.pack [(1,7,8)])))) (.pack [(6,7,8),(2,4,6)])))) (.pack [(1,6,7),(3,6,7),(1,5,7)]))
theorem a0851 : certify 1068265 t0851 = true := by decide +kernel
#print axioms a0851
def t0852 : Ticket := .alt (.pack [(3,7,8),(1,4,6),(1,6,8),(1,6,7),(2,7,8),(1,7,8),(0,3,7),(0,6,7),(0,6,8),(1,3,8),(0,3,8),(1,5,8),(0,2,7)]) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.cut 5 (.alt (.alt (.cap 0 [(5,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.tie 3 4 2) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.cut 2 (.tie 2 4 2) (.pack [(1,7,8)])))) (.alt (.pack [(2,7,8),(1,7,8)]) (.cut 2 (.tie 2 4 2) (.pack [(1,7,8)])))))) (.alt (.pack [(1,4,6),(3,4,8),(2,4,8)]) (.cut 7 (.alt (.tie 4 7 2) (.alt (.tie 4 7 3) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 7 3) (.cut 2 (.alt (.tie 2 3 2) (.alt (.tie 2 3 7) (.tie 2 7 3))) (.alt (.pack [(3,7,8)]) (.cut 1 (.alt (.tie 1 7 3) (.tie 1 7 4)) (.pack [(4,6,8)])))))) (.alt (.pack [(2,4,8)]) (.cut 1 (.alt (.tie 1 7 3) (.tie 1 7 4)) (.pack [(0,6,7)])))))) (.alt (.pack [(1,4,6)]) (.cut 8 (.cut 3 (.cut 2 (.tie 2 3 2) (.pack [(3,7,8)])) (.pack [(2,7,8)])) (.pack [(1,4,6)]))))))) (.alt (.pack [(1,6,8),(1,6,7),(1,5,8)]) (.cut 7 (.cut 0 (.alt (.cap 0 [(0,1,0)]) (.alt (.tie 0 7 2) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 0 6 2)) (.alt (.tie 6 7 4) (.cut 5 (.tie 0 5 2) (.pack [(1,3,8)])))) (.alt (.pack [(1,7,8)]) (.cut 8 (.tie 7 8 4) (.pack [(1,6,7)])))))) (.alt (.pack [(3,7,8),(3,6,8)]) (.cut 8 (.alt (.tie 7 8 4) (.cut 6 (.tie 6 7 4) (.pack [(1,7,8)]))) (.pack [(3,6,7),(0,3,7)])))) (.pack [(1,6,8),(0,3,8)]))))
theorem a0852 : certify 1198281 t0852 = true := by decide +kernel
#print axioms a0852
end Formal384b.Q13NineWord
