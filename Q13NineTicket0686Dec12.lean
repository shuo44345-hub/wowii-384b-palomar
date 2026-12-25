module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0686 : Ticket := .pack [(6,7,8),(0,1,8)]
theorem a0686 : certify 1705084 t0686 = true := by decide +kernel
#print axioms a0686
def t0687 : Ticket := .pack [(1,6,8),(0,2,6),(1,7,8)]
theorem a0687 : certify 1705053 t0687 = true := by decide +kernel
#print axioms a0687
def t0688 : Ticket := .pack [(6,7,8),(1,6,8)]
theorem a0688 : certify 1705085 t0688 = true := by decide +kernel
#print axioms a0688
def t0689 : Ticket := .pack [(2,3,8),(0,1,8),(6,7,8),(2,3,7),(0,1,7)]
theorem a0689 : certify 148710 t0689 = true := by decide +kernel
#print axioms a0689
def t0690 : Ticket := .alt (.pack [(2,7,8),(0,7,8),(3,6,8),(0,1,4),(2,3,7),(3,6,7),(3,7,8),(0,2,8),(1,7,8),(2,3,8)]) (.cut 6 (.cut 3 (.cut 1 (.tie 1 3 2) (.pack [(3,6,7)])) (.pack [(2,7,8)])) (.pack [(3,7,8)]))
theorem a0690 : certify 540902 t0690 = true := by decide +kernel
#print axioms a0690
def t0691 : Ticket := .pack [(6,7,8),(1,6,8),(1,6,7),(0,1,8),(1,7,8),(0,1,7)]
theorem a0691 : certify 541926 t0691 = true := by decide +kernel
#print axioms a0691
def t0692 : Ticket := .pack [(6,7,8),(3,6,7),(1,6,7),(2,3,8),(0,1,8)]
theorem a0692 : certify 672998 t0692 = true := by decide +kernel
#print axioms a0692
end Formal384b.Q13NineWord
