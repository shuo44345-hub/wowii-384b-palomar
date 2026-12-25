module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0174 : Ticket := .pack [(4,6,7),(2,5,6),(6,7,8)]
theorem a0174 : certify 2072112 t0174 = true := by decide +kernel
#print axioms a0174
def t0175 : Ticket := .pack [(5,6,7),(5,6,8),(2,6,7),(1,5,7)]
theorem a0175 : certify 2075952 t0175 = true := by decide +kernel
#print axioms a0175
def t0176 : Ticket := .pack [(4,5,6)]
theorem a0176 : certify 2078000 t0176 = true := by decide +kernel
#print axioms a0176
def t0177 : Ticket := .alt (.pack [(1,2,6),(2,6,7),(1,5,7),(2,6,8),(0,5,8)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 9) (.cut 6 (.tie 6 8 9) (.pack [(2,7,8)]))) (.pack [(2,6,8),(1,2,8)])) (.pack [(2,6,7)]))
theorem a0177 : certify 2079777 t0177 = true := by decide +kernel
#print axioms a0177
def t0178 : Ticket := .pack [(0,2,4),(0,1,3)]
theorem a0178 : certify 2083184 t0178 = true := by decide +kernel
#print axioms a0178
def t0179 : Ticket := .pack [(0,1,3),(5,6,7),(2,5,7),(1,6,7),(1,2,6)]
theorem a0179 : certify 2083618 t0179 = true := by decide +kernel
#print axioms a0179
def t0180 : Ticket := .pack [(6,7,8)]
theorem a0180 : certify 2084144 t0180 = true := by decide +kernel
#print axioms a0180
def t0181 : Ticket := .pack [(6,7,8)]
theorem a0181 : certify 2086448 t0181 = true := by decide +kernel
#print axioms a0181
end Formal384b.Q13NineWord
