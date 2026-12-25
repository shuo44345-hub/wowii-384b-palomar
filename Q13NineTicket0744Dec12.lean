module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0744 : Ticket := .pack [(1,7,8),(0,6,7),(2,6,8),(0,3,8),(2,6,7),(0,3,7),(0,6,8)]
theorem a0744 : certify 1180907 t0744 = true := by decide +kernel
#print axioms a0744
def t0745 : Ticket := .alt (.pack [(2,7,8),(1,7,8),(1,4,6),(0,6,8),(0,6,7),(1,6,7),(0,1,6),(3,7,8),(1,6,8)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.cut 5 (.alt (.tie 5 6 2) (.cut 3 (.tie 3 5 2) (.pack [(2,7,8)]))) (.pack [(1,4,6)]))) (.pack [(1,7,8)])) (.pack [(0,6,8)]))
theorem a0745 : certify 1196235 t0745 = true := by decide +kernel
#print axioms a0745
def t0746 : Ticket := .pack [(0,7,8),(6,7,8),(0,6,7),(0,6,8),(1,6,7),(2,7,8)]
theorem a0746 : certify 1196267 t0746 = true := by decide +kernel
#print axioms a0746
def t0747 : Ticket := .pack [(1,7,8),(0,6,8),(0,6,7),(6,7,8),(1,2,7),(2,4,6),(2,3,8),(2,3,7),(1,5,7)]
theorem a0747 : certify 1197259 t0747 = true := by decide +kernel
#print axioms a0747
def t0748 : Ticket := .pack [(6,7,8),(0,6,7),(4,6,7)]
theorem a0748 : certify 1197291 t0748 = true := by decide +kernel
#print axioms a0748
def t0749 : Ticket := .alt (.pack [(2,6,8),(0,1,6),(2,6,7),(1,6,8),(0,6,8),(1,6,7),(0,6,7),(1,4,8),(1,4,7),(2,7,8),(2,4,8),(1,5,8),(2,3,6),(2,4,7),(0,3,8),(0,5,8),(0,3,7),(2,3,8),(1,4,6),(1,4,5),(0,3,5)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 7 (.alt (.alt (.cap 0 [(7,1,0)]) (.tie 6 7 2)) (.alt (.tie 6 7 3) (.cut 8 (.tie 6 8 3) (.pack [(2,6,7)])))) (.alt (.pack [(2,6,8)]) (.cut 2 (.alt (.tie 2 6 3) (.cut 4 (.tie 4 6 2) (.pack [(1,5,8)]))) (.pack [(1,4,6)]))))) (.alt (.pack [(2,7,8)]) (.cut 7 (.cut 4 (.tie 4 7 2) (.pack [(1,5,8)])) (.pack [(2,6,8)]))))
theorem a0749 : certify 1704139 t0749 = true := by decide +kernel
#print axioms a0749
def t0750 : Ticket := .pack [(0,7,8),(1,6,7),(1,6,8),(2,6,8),(0,6,8),(2,6,7),(0,6,7)]
theorem a0750 : certify 1704171 t0750 = true := by decide +kernel
#print axioms a0750
def t0751 : Ticket := .pack [(2,6,7),(6,7,8),(1,6,7),(0,6,7),(1,4,8)]
theorem a0751 : certify 1705195 t0751 = true := by decide +kernel
#print axioms a0751
end Formal384b.Q13NineWord
