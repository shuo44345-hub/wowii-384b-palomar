module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0736 : Ticket := .alt (.pack [(6,7,8),(2,6,7),(1,6,7),(1,6,8),(2,4,8),(2,4,7),(1,4,6),(0,1,8)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.cut 6 (.tie 1 6 2) (.pack [(3,7,8)]))) (.pack [(6,7,8)])) (.pack [(2,3,6),(3,6,7)]))
theorem a0736 : certify 1720554 t0736 = true := by decide +kernel
#print axioms a0736
def t0737 : Ticket := .pack [(6,7,8)]
theorem a0737 : certify 1721578 t0737 = true := by decide +kernel
#print axioms a0737
def t0738 : Ticket := .pack [(2,6,8),(2,6,7),(6,7,8),(1,6,8),(1,6,7),(0,6,8),(0,6,7),(1,4,8)]
theorem a0738 : certify 656619 t0738 = true := by decide +kernel
#print axioms a0738
def t0739 : Ticket := .pack [(2,7,8),(1,6,8),(1,6,7),(0,6,7),(2,6,8),(6,7,8),(0,6,8),(2,6,7),(4,7,8),(3,7,8)]
theorem a0739 : certify 671947 t0739 = true := by decide +kernel
#print axioms a0739
def t0740 : Ticket := .pack [(1,6,7),(1,6,8),(0,7,8),(0,3,7),(6,7,8),(1,5,6),(0,3,8),(2,4,7),(2,3,6)]
theorem a0740 : certify 671979 t0740 = true := by decide +kernel
#print axioms a0740
def t0741 : Ticket := .pack [(6,7,8),(2,6,7),(1,6,7)]
theorem a0741 : certify 673003 t0741 = true := by decide +kernel
#print axioms a0741
def t0742 : Ticket := .pack [(6,7,8),(1,6,7),(0,6,7),(2,7,8),(1,7,8),(0,7,8),(2,6,8),(0,1,8)]
theorem a0742 : certify 1066219 t0742 = true := by decide +kernel
#print axioms a0742
def t0743 : Ticket := .pack [(1,7,8)]
theorem a0743 : certify 1180875 t0743 = true := by decide +kernel
#print axioms a0743
end Formal384b.Q13NineWord
