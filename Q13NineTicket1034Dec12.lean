module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t1034 : Ticket := .pack [(3,4,5),(2,6,8)]
theorem a1034 : certify 1710575 t1034 = true := by decide +kernel
#print axioms a1034
def t1035 : Ticket := .pack [(3,4,5)]
theorem a1035 : certify 1711599 t1035 = true := by decide +kernel
#print axioms a1035
def t1036 : Ticket := .pack [(6,7,8)]
theorem a1036 : certify 1727983 t1036 = true := by decide +kernel
#print axioms a1036
def t1037 : Ticket := .pack [(4,6,7)]
theorem a1037 : certify 712175 t1037 = true := by decide +kernel
#print axioms a1037
def t1038 : Ticket := .alt (.pack [(4,7,8),(3,4,6),(2,4,5),(3,7,8),(2,7,8),(1,7,8),(0,7,8)]) (.cut 6 (.cut 5 (.tie 5 6 3) (.pack [(3,4,6),(2,4,6)])) (.pack [(3,4,5),(2,4,5)]))
theorem a1038 : certify 1087951 t1038 = true := by decide +kernel
#print axioms a1038
def t1039 : Ticket := .pack [(0,7,8),(0,4,5),(0,3,5)]
theorem a1039 : certify 1087983 t1039 = true := by decide +kernel
#print axioms a1039
def t1040 : Ticket := .pack [(1,4,5),(4,6,8)]
theorem a1040 : certify 1089007 t1040 = true := by decide +kernel
#print axioms a1040
def t1041 : Ticket := .pack [(2,4,5)]
theorem a1041 : certify 1105391 t1041 = true := by decide +kernel
#print axioms a1041
end Formal384b.Q13NineWord
