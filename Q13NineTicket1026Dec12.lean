module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t1026 : Ticket := .pack [(3,4,5),(1,2,5)]
theorem a1026 : certify 1727887 t1026 = true := by decide +kernel
#print axioms a1026
def t1027 : Ticket := .pack [(6,7,8)]
theorem a1027 : certify 1727919 t1027 = true := by decide +kernel
#print axioms a1027
def t1028 : Ticket := .pack [(3,4,7)]
theorem a1028 : certify 679407 t1028 = true := by decide +kernel
#print axioms a1028
def t1029 : Ticket := .alt (.pack [(3,4,5),(2,7,8),(1,2,6),(2,6,8),(1,2,5),(4,6,8),(2,6,7),(1,6,8),(1,6,7),(0,6,8),(0,6,7)]) (.cut 6 (.cut 4 (.alt (.tie 4 6 3) (.cut 5 (.tie 4 5 3) (.pack [(1,2,6)]))) (.pack [(2,3,5)])) (.pack [(1,2,5)]))
theorem a1029 : certify 1186255 t1029 = true := by decide +kernel
#print axioms a1029
def t1030 : Ticket := .pack [(3,4,5),(0,7,8),(0,2,5)]
theorem a1030 : certify 1186287 t1030 = true := by decide +kernel
#print axioms a1030
def t1031 : Ticket := .pack [(3,4,5),(4,6,7)]
theorem a1031 : certify 1187311 t1031 = true := by decide +kernel
#print axioms a1031
def t1032 : Ticket := .pack [(3,4,5)]
theorem a1032 : certify 1203695 t1032 = true := by decide +kernel
#print axioms a1032
def t1033 : Ticket := .pack [(3,4,5),(2,6,7),(2,6,8)]
theorem a1033 : certify 1710543 t1033 = true := by decide +kernel
#print axioms a1033
end Formal384b.Q13NineWord
