module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0803 : Ticket := .alt (.pack [(4,7,8),(6,7,8),(3,7,8),(2,7,8),(0,1,6),(1,7,8),(0,7,8),(4,6,8),(4,6,7),(3,6,8),(3,6,7),(2,6,8),(2,6,7)]) (.cut 6 (.cut 5 (.cut 1 (.cut 0 (.tie 0 1 2) (.pack [(1,7,8)])) (.pack [(0,7,8)])) (.pack [(0,1,6)])) (.pack [(0,1,5)]))
theorem a0803 : certify 1720782 t0803 = true := by decide +kernel
#print axioms a0803
def t0804 : Ticket := .pack [(0,1,5),(1,6,7),(4,6,7)]
theorem a0804 : certify 1720814 t0804 = true := by decide +kernel
#print axioms a0804
def t0805 : Ticket := .pack [(6,7,8)]
theorem a0805 : certify 1721838 t0805 = true := by decide +kernel
#print axioms a0805
def t0806 : Ticket := .pack [(1,6,7)]
theorem a0806 : certify 673263 t0806 = true := by decide +kernel
#print axioms a0806
def t0807 : Ticket := .alt (.pack [(1,7,8),(0,6,8),(0,4,6),(0,6,7),(0,5,8),(1,6,8),(0,7,8),(1,5,8),(1,6,7),(1,3,7),(1,3,8),(4,6,8),(1,4,6),(4,6,7)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 1 (.alt (.tie 1 5 3) (.cut 0 (.tie 0 1 3) (.pack [(1,7,8),(1,6,7),(1,6,8)]))) (.pack [(0,7,8),(0,6,7),(0,6,8)]))) (.alt (.pack [(1,3,8),(1,3,7),(1,4,6),(2,3,8)]) (.cut 6 (.cut 4 (.alt (.tie 4 6 2) (.alt (.tie 4 6 3) (.cut 7 (.tie 6 7 3) (.pack [(1,6,8),(1,4,6)])))) (.pack [(2,3,8),(3,7,8),(2,3,7)])) (.pack [(1,7,8),(1,4,7),(1,3,8),(1,3,7)]))))
theorem a0807 : certify 1196495 t0807 = true := by decide +kernel
#print axioms a0807
def t0808 : Ticket := .pack [(0,7,8),(1,6,7),(1,6,8),(6,7,8),(1,7,8)]
theorem a0808 : certify 1196527 t0808 = true := by decide +kernel
#print axioms a0808
def t0809 : Ticket := .pack [(0,1,5)]
theorem a0809 : certify 1197551 t0809 = true := by decide +kernel
#print axioms a0809
def t0810 : Ticket := .alt (.pack [(1,6,8),(1,6,7),(0,5,8),(1,4,6),(1,5,8),(0,7,8),(0,6,8),(1,7,8),(0,6,7),(0,3,6),(1,4,8)]) (.cut 1 (.cut 0 (.tie 0 1 3) (.pack [(1,6,7)])) (.pack [(0,6,7)]))
theorem a0810 : certify 1720783 t0810 = true := by decide +kernel
#print axioms a0810
end Formal384b.Q13NineWord
