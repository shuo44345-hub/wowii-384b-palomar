module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0046 : Ticket := .alt (.pack [(1,4,6),(4,6,7),(1,5,7),(4,6,8),(0,5,8),(6,7,8)]) (.cut 8 (.cut 7 (.alt (.tie 7 8 8) (.cut 6 (.tie 6 8 8) (.pack [(4,7,8)]))) (.pack [(4,6,8),(1,4,8)])) (.pack [(4,6,7)]))
theorem a0046 : certify 1569825 t0046 = true := by decide +kernel
#print axioms a0046
def t0047 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0047 : certify 1728152 t0047 = true := by decide +kernel
#print axioms a0047
def t0048 : Ticket := .pack [(0,4,6),(4,5,7),(0,6,7),(0,3,6),(1,3,7),(4,5,8),(2,5,7),(1,3,8),(2,5,8)]
theorem a0048 : certify 1760785 t0048 = true := by decide +kernel
#print axioms a0048
def t0049 : Ticket := .pack [(6,7,8)]
theorem a0049 : certify 1760816 t0049 = true := by decide +kernel
#print axioms a0049
def t0050 : Ticket := .pack [(6,7,8),(4,5,6),(1,6,7),(3,4,5)]
theorem a0050 : certify 1764144 t0050 = true := by decide +kernel
#print axioms a0050
def t0051 : Ticket := .pack [(6,7,8)]
theorem a0051 : certify 1764656 t0051 = true := by decide +kernel
#print axioms a0051
def t0052 : Ticket := .alt (.pack [(6,7,8),(4,5,6),(1,6,7)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(4,5,8)])) (.pack [(4,5,7)]))
theorem a0052 : certify 1796904 t0052 = true := by decide +kernel
#print axioms a0052
def t0053 : Ticket := .pack [(6,7,8),(4,5,7),(1,6,7),(1,5,6),(4,5,8),(5,7,8),(3,4,6),(1,6,8),(1,5,8)]
theorem a0053 : certify 1798576 t0053 = true := by decide +kernel
#print axioms a0053
end Formal384b.Q13NineWord
