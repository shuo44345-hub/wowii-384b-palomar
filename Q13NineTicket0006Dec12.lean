module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0006 : Ticket := .alt (.pack [(3,4,6),(5,6,7),(0,5,6),(2,4,8),(3,4,8),(2,4,6),(1,7,8),(3,4,7),(0,3,5)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.tie 6 7 3)) (.pack [(5,7,8)])) (.pack [(5,6,8)]))
theorem a0006 : certify 487208 t0006 = true := by decide +kernel
#print axioms a0006
def t0007 : Ticket := .alt (.pack [(3,4,6),(5,6,7),(3,4,8),(3,4,7),(4,6,7),(4,6,8),(0,5,8),(0,4,8),(1,2,3),(0,1,2)]) (.cut 3 (.cut 0 (.alt (.alt (.tie 0 3 2) (.tie 0 3 3)) (.alt (.tie 0 3 4) (.cut 7 (.alt (.tie 0 7 4) (.alt (.tie 3 7 4) (.tie 3 7 5))) (.pack [(3,4,6),(4,6,8)])))) (.pack [(1,2,3)])) (.pack [(0,1,2)]))
theorem a0007 : certify 489252 t0007 = true := by decide +kernel
#print axioms a0007
def t0008 : Ticket := .pack [(1,5,6),(0,4,6),(1,5,8),(3,7,8)]
theorem a0008 : certify 521520 t0008 = true := by decide +kernel
#print axioms a0008
def t0009 : Ticket := .pack [(4,5,6),(1,6,7),(5,6,7),(3,4,5),(6,7,8),(2,6,7),(3,5,6)]
theorem a0009 : certify 716592 t0009 = true := by decide +kernel
#print axioms a0009
def t0010 : Ticket := .alt (.pack [(4,5,6),(3,4,7),(5,6,7),(0,5,6),(3,4,8),(5,6,8),(4,5,8),(2,4,8),(2,4,7)]) (.cut 8 (.cut 6 (.alt (.tie 6 8 3) (.cut 7 (.tie 6 7 3) (.pack [(4,5,6)]))) (.pack [(4,5,8),(4,5,7)])) (.pack [(5,6,7),(4,5,6)]))
theorem a0010 : certify 749352 t0010 = true := by decide +kernel
#print axioms a0010
def t0011 : Ticket := .pack [(0,4,5),(5,6,7),(3,4,7),(3,6,7)]
theorem a0011 : certify 751396 t0011 = true := by decide +kernel
#print axioms a0011
def t0012 : Ticket := .pack [(5,6,7),(3,5,6),(1,4,5),(5,6,8),(4,5,6)]
theorem a0012 : certify 783920 t0012 = true := by decide +kernel
#print axioms a0012
def t0013 : Ticket := .pack [(3,5,6),(4,7,8),(4,5,6)]
theorem a0013 : certify 908848 t0013 = true := by decide +kernel
#print axioms a0013
end Formal384b.Q13NineWord
