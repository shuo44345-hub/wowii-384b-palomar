module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0864 : Ticket := .alt (.pack [(1,6,7),(1,6,8),(3,7,8),(0,3,6),(1,4,6),(0,6,7),(1,4,7),(0,2,6),(1,7,8),(1,4,8),(1,5,6),(0,6,8)]) (.cut 7 (.cut 1 (.alt (.alt (.tie 1 7 2) (.tie 1 7 3)) (.alt (.tie 1 7 4) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 7 3) (.cut 5 (.tie 0 5 2) (.pack [(0,3,8),(0,2,8)])))) (.pack [(3,6,8)])))) (.pack [(0,6,7)])) (.pack [(1,6,8)]))
theorem a0864 : certify 1722569 t0864 = true := by decide +kernel
#print axioms a0864
def t0865 : Ticket := .pack [(1,6,7),(6,7,8),(0,3,6),(1,6,8),(0,3,7),(0,3,8),(1,4,6)]
theorem a0865 : certify 1722601 t0865 = true := by decide +kernel
#print axioms a0865
def t0866 : Ticket := .pack [(1,6,7),(6,7,8),(0,6,7),(3,4,8),(0,3,6)]
theorem a0866 : certify 1723593 t0866 = true := by decide +kernel
#print axioms a0866
def t0867 : Ticket := .pack [(6,7,8)]
theorem a0867 : certify 1723625 t0867 = true := by decide +kernel
#print axioms a0867
def t0868 : Ticket := .pack [(2,6,8),(2,6,7),(3,6,7),(2,4,7),(1,4,7),(0,3,7),(6,7,8),(0,1,8)]
theorem a0868 : certify 543979 t0868 = true := by decide +kernel
#print axioms a0868
def t0869 : Ticket := .alt (.pack [(2,6,8),(2,6,7),(1,7,8),(0,3,8),(0,3,7),(3,7,8),(2,7,8)]) (.cut 8 (.cut 7 (.cut 3 (.tie 3 7 2) (.pack [(2,7,8)])) (.pack [(2,6,8)])) (.pack [(2,6,7)]))
theorem a0869 : certify 658635 t0869 = true := by decide +kernel
#print axioms a0869
def t0870 : Ticket := .pack [(2,6,8),(2,6,7),(0,3,8),(0,3,7)]
theorem a0870 : certify 658667 t0870 = true := by decide +kernel
#print axioms a0870
def t0871 : Ticket := .pack [(0,6,7),(0,6,8),(2,6,7),(2,6,8),(6,7,8),(2,7,8),(3,4,8)]
theorem a0871 : certify 675019 t0871 = true := by decide +kernel
#print axioms a0871
end Formal384b.Q13NineWord
