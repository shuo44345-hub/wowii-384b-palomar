module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0022 : Ticket := .alt (.pack [(5,6,8),(5,6,7),(2,6,8),(1,5,8),(6,7,8),(5,7,8),(2,6,7),(1,5,7),(4,7,8),(3,4,8),(3,7,8)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.cut 0 (.alt (.tie 0 1 2) (.alt (.tie 0 2 2) (.cut 6 (.cut 4 (.alt (.tie 4 6 5) (.tie 4 6 9)) (.alt (.pack [(2,6,8),(2,6,7)]) (.cut 5 (.cut 3 (.tie 3 5 5) (.pack [(0,1,2)])) (.pack [(2,6,8),(2,6,7)])))) (.alt (.pack [(1,5,8),(1,5,7)]) (.cut 5 (.cut 3 (.tie 3 5 5) (.pack [(1,5,8),(1,5,7)])) (.pack [(2,6,8),(2,6,7)])))))) (.pack [(2,4,6),(1,3,5)])))) (.pack [(3,5,6)])) (.pack [(4,5,6)]))
theorem a0022 : certify 1027376 t0022 = true := by decide +kernel
#print axioms a0022
def t0023 : Ticket := .pack [(5,6,7),(4,5,6),(4,6,7),(2,4,5),(6,7,8)]
theorem a0023 : certify 1037872 t0023 = true := by decide +kernel
#print axioms a0023
def t0024 : Ticket := .pack [(5,6,7),(4,7,8)]
theorem a0024 : certify 1041968 t0024 = true := by decide +kernel
#print axioms a0024
def t0025 : Ticket := .alt (.pack [(1,5,6),(5,6,7),(0,4,5),(1,4,6),(0,2,3),(1,2,3)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 5) (.cut 6 (.cut 5 (.tie 5 6 2) (.pack [(0,4,7)])) (.pack [(1,4,7)]))) (.pack [(5,6,8)])) (.pack [(5,6,7)]))
theorem a0025 : certify 1045025 t0025 = true := by decide +kernel
#print axioms a0025
def t0026 : Ticket := .alt (.pack [(4,5,6),(3,6,7),(3,6,8),(2,5,7),(4,6,8),(4,5,8),(6,7,8),(4,6,7),(5,7,8),(4,5,7),(3,4,6),(2,5,8),(2,4,5),(1,7,8),(0,4,6),(0,4,5)]) (.cut 3 (.cut 0 (.alt (.tie 0 3 2) (.alt (.tie 0 3 3) (.cut 2 (.alt (.alt (.tie 0 2 2) (.tie 0 2 3)) (.alt (.tie 2 3 3) (.alt (.tie 2 3 5) (.cut 7 (.alt (.alt (.tie 2 7 3) (.tie 2 7 4)) (.alt (.tie 3 7 3) (.alt (.tie 3 7 4) (.cut 4 (.alt (.alt (.tie 2 4 4) (.tie 3 4 4)) (.alt (.tie 4 7 3) (.tie 4 7 6))) (.pack [(5,6,7),(6,7,8),(5,7,8)]))))) (.alt (.pack [(4,5,6),(4,6,8),(4,5,8)]) (.cut 8 (.alt (.tie 2 8 4) (.tie 3 8 4)) (.pack [(4,5,6)]))))))) (.alt (.pack [(0,1,3)]) (.cut 6 (.tie 0 6 2) (.pack [(5,7,8)])))))) (.alt (.pack [(3,4,6),(2,4,5),(3,6,7)]) (.cut 4 (.tie 3 4 3) (.pack [(5,6,7)])))) (.alt (.pack [(0,1,2),(6,7,8)]) (.cut 8 (.cut 7 (.cut 4 (.tie 4 7 6) (.pack [(5,6,7)])) (.pack [(4,5,6)])) (.pack [(0,1,2)]))))
theorem a0026 : certify 1171248 t0026 = true := by decide +kernel
#print axioms a0026
def t0027 : Ticket := .alt (.pack [(3,4,6),(3,6,7),(3,6,8),(2,4,6),(4,6,7),(4,6,8),(1,2,4),(2,4,8),(0,5,7)]) (.cut 8 (.cut 1 (.alt (.tie 1 8 4) (.cut 6 (.alt (.tie 1 6 2) (.alt (.tie 6 8 6) (.cut 7 (.tie 6 7 2) (.pack [(4,5,6)])))) (.pack [(4,5,7),(5,7,8),(3,7,8)]))) (.pack [(0,3,5),(0,2,8)])) (.pack [(3,6,7),(3,4,6),(2,4,6)]))
theorem a0027 : certify 1175336 t0027 = true := by decide +kernel
#print axioms a0027
def t0028 : Ticket := .alt (.pack [(3,4,6),(0,4,5),(3,6,8),(3,6,7),(1,2,3),(6,7,8)]) (.cut 8 (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(5,7,8)])) (.pack [(4,6,7)])) (.pack [(3,4,6)]))
theorem a0028 : certify 1177380 t0028 = true := by decide +kernel
#print axioms a0028
def t0029 : Ticket := .alt (.pack [(3,4,6),(3,4,5),(0,6,8),(4,5,8),(1,2,3),(6,7,8),(0,5,8),(3,4,8),(4,6,8),(5,7,8),(3,4,7),(2,3,4),(1,3,4),(0,1,2)]) (.cut 3 (.cut 2 (.alt (.alt (.tie 2 3 2) (.tie 2 3 3)) (.alt (.tie 2 3 4) (.cut 1 (.alt (.alt (.tie 1 2 2) (.tie 1 2 3)) (.alt (.tie 1 2 4) (.alt (.tie 1 3 2) (.tie 1 3 4)))) (.pack [(0,2,6),(3,4,8)])))) (.pack [(0,1,6),(1,3,7)])) (.pack [(0,1,2)]))
theorem a0029 : certify 1275660 t0029 = true := by decide +kernel
#print axioms a0029
end Formal384b.Q13NineWord
