module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0702 : Ticket := .pack [(1,7,8),(1,6,7),(1,2,8),(1,6,8),(1,2,7)]
theorem a0702 : certify 541927 t0702 = true := by decide +kernel
#print axioms a0702
def t0703 : Ticket := .alt (.pack [(1,7,8),(2,3,4),(2,3,8),(2,3,7),(0,6,7),(0,6,8),(0,7,8),(1,6,7),(1,6,8),(6,7,8),(3,7,8),(1,3,8),(1,3,7),(1,4,8),(0,4,8),(3,6,8),(3,6,7)]) (.cut 4 (.cut 1 (.alt (.tie 1 4 2) (.cut 0 (.tie 0 1 2) (.pack [(1,7,8)]))) (.pack [(0,7,8),(0,6,7),(0,6,8)])) (.pack [(2,3,7)]))
theorem a0703 : certify 671943 t0703 = true := by decide +kernel
#print axioms a0703
def t0704 : Ticket := .pack [(1,6,7),(2,3,8),(1,6,8),(2,3,7),(1,7,8)]
theorem a0704 : certify 671975 t0704 = true := by decide +kernel
#print axioms a0704
def t0705 : Ticket := .pack [(1,6,7),(6,7,8),(3,6,7)]
theorem a0705 : certify 672999 t0705 = true := by decide +kernel
#print axioms a0705
end Formal384b.Q13NineWord
