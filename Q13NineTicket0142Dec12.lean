module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0142 : Ticket := .pack [(6,7,8)]
theorem a0142 : certify 1832496 t0142 = true := by decide +kernel
#print axioms a0142
def t0143 : Ticket := .pack [(0,1,2),(2,3,6),(1,3,5),(3,4,8)]
theorem a0143 : certify 1850804 t0143 = true := by decide +kernel
#print axioms a0143
def t0144 : Ticket := .pack [(1,3,6),(0,2,5),(0,1,4)]
theorem a0144 : certify 1875572 t0144 = true := by decide +kernel
#print axioms a0144
def t0145 : Ticket := .alt (.pack [(3,5,6),(2,4,6),(1,4,5),(6,7,8),(3,5,8),(5,7,8),(4,7,8),(3,6,8),(2,6,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 3) (.alt (.tie 6 7 5) (.cut 5 (.alt (.alt (.tie 5 6 3) (.alt (.tie 5 6 5) (.tie 5 6 6))) (.alt (.tie 5 7 3) (.alt (.tie 5 7 5) (.cut 4 (.alt (.alt (.alt (.tie 4 5 3) (.tie 4 5 5)) (.alt (.tie 4 5 6) (.tie 4 6 3))) (.alt (.alt (.tie 4 6 5) (.tie 4 6 6)) (.alt (.tie 4 7 3) (.tie 4 7 5)))) (.pack [(2,6,7),(1,5,7)]))))) (.alt (.pack [(3,6,7),(1,4,7)]) (.cut 4 (.tie 4 6 6) (.pack [(2,6,7)])))))) (.alt (.pack [(3,5,7),(2,4,7),(0,2,3)]) (.cut 3 (.tie 3 7 3) (.pack [(5,7,8)])))) (.alt (.pack [(3,5,6),(2,4,6),(1,4,5)]) (.cut 8 (.cut 6 (.cut 5 (.tie 5 6 3) (.pack [(3,6,8)])) (.pack [(3,5,8)])) (.pack [(3,5,6)]))))
theorem a0145 : certify 1879288 t0145 = true := by decide +kernel
#print axioms a0145
def t0146 : Ticket := .pack [(2,3,6),(1,3,5),(0,2,4)]
theorem a0146 : certify 1879412 t0146 = true := by decide +kernel
#print axioms a0146
def t0147 : Ticket := .pack [(2,3,6),(1,2,5),(0,3,4)]
theorem a0147 : certify 1879474 t0147 = true := by decide +kernel
#print axioms a0147
def t0148 : Ticket := .pack [(0,3,6),(3,6,7),(3,5,6),(4,6,7),(3,6,8),(4,5,8),(3,5,8)]
theorem a0148 : certify 1892016 t0148 = true := by decide +kernel
#print axioms a0148
def t0149 : Ticket := .pack [(0,3,5),(3,6,7),(4,6,7)]
theorem a0149 : certify 1896104 t0149 = true := by decide +kernel
#print axioms a0149
end Formal384b.Q13NineWord
