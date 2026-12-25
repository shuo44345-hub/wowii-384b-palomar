module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0716 : Ticket := .alt (.pack [(1,4,8),(2,6,8),(6,7,8),(2,3,4),(0,1,7),(0,3,8),(1,6,7),(1,6,8),(0,3,7),(0,1,8),(2,6,7),(1,4,7),(3,4,7),(2,4,7),(3,4,8),(2,4,8),(1,7,8),(0,1,6)]) (.cut 4 (.cut 7 (.alt (.tie 4 7 3) (.cut 1 (.tie 1 7 2) (.pack [(6,7,8)]))) (.alt (.pack [(1,4,8)]) (.cut 6 (.tie 4 6 3) (.pack [(2,4,8)])))) (.pack [(2,3,8),(2,3,7)]))
theorem a0716 : certify 655594 t0716 = true := by decide +kernel
#print axioms a0716
def t0717 : Ticket := .pack [(6,7,8),(0,1,8),(0,1,7),(0,1,6),(1,6,8),(0,6,8),(1,6,7),(1,4,7)]
theorem a0717 : certify 656618 t0717 = true := by decide +kernel
#print axioms a0717
def t0718 : Ticket := .alt (.pack [(1,4,8),(2,6,8),(0,3,8),(2,3,4),(6,7,8),(2,7,8),(2,6,7),(0,1,6),(4,7,8),(3,7,8),(1,6,7),(0,6,7),(3,4,7),(2,4,8),(2,4,7),(2,3,8),(2,3,7),(1,6,8),(1,4,5),(0,6,8),(0,3,5),(0,1,7),(1,7,8),(0,7,8)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.alt (.tie 1 4 3) (.cut 3 (.alt (.tie 1 3 2) (.tie 3 4 2)) (.pack [(2,7,8),(4,7,8)])))) (.alt (.pack [(0,6,7),(0,6,8)]) (.cut 3 (.tie 3 4 2) (.pack [(2,7,8)])))) (.alt (.pack [(2,3,7),(2,3,8)]) (.cut 6 (.cut 3 (.alt (.tie 3 6 2) (.cut 1 (.tie 1 3 2) (.pack [(0,6,7)]))) (.pack [(2,7,8)])) (.pack [(0,1,7),(0,1,8)]))))
theorem a0718 : certify 671946 t0718 = true := by decide +kernel
#print axioms a0718
def t0719 : Ticket := .alt (.pack [(6,7,8),(0,3,8),(2,3,4),(2,6,7),(0,1,8),(1,6,7),(2,4,8),(2,6,8),(1,6,8),(2,4,7),(0,1,7),(0,7,8),(0,3,7)]) (.cut 7 (.cut 3 (.tie 3 7 2) (.alt (.pack [(2,4,7)]) (.cut 1 (.tie 1 7 2) (.pack [(6,7,8)])))) (.pack [(0,1,8),(2,6,8)]))
theorem a0719 : certify 671978 t0719 = true := by decide +kernel
#print axioms a0719
def t0720 : Ticket := .alt (.pack [(6,7,8),(2,6,7),(0,1,8)]) (.cut 8 (.cut 7 (.tie 7 8 2) (.pack [(2,6,8)])) (.pack [(2,6,7)]))
theorem a0720 : certify 673002 t0720 = true := by decide +kernel
#print axioms a0720
def t0721 : Ticket := .pack [(2,7,8)]
theorem a0721 : certify 1065162 t0721 = true := by decide +kernel
#print axioms a0721
def t0722 : Ticket := .pack [(2,7,8)]
theorem a0722 : certify 1065194 t0722 = true := by decide +kernel
#print axioms a0722
def t0723 : Ticket := .pack [(6,7,8),(2,7,8),(0,1,8),(0,1,7)]
theorem a0723 : certify 1066218 t0723 = true := by decide +kernel
#print axioms a0723
end Formal384b.Q13NineWord
