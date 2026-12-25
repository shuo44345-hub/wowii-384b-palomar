module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0886 : Ticket := .alt (.pack [(2,6,8),(2,6,7),(0,7,8),(1,6,7),(0,3,8),(1,6,8),(0,3,7),(6,7,8),(2,7,8),(1,7,8),(0,6,7)]) (.cut 4 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 4 5 3) (.cut 2 (.alt (.tie 2 5 2) (.cut 1 (.alt (.tie 1 2 2) (.tie 1 5 2)) (.pack [(2,6,8)]))) (.alt (.pack [(1,6,8)]) (.cut 1 (.tie 1 5 2) (.pack [(3,6,8)])))))) (.alt (.pack [(0,3,6)]) (.cut 0 (.tie 0 4 2) (.pack [(6,7,8)])))) (.pack [(0,3,5),(2,6,7)]))
theorem a0886 : certify 1706219 t0886 = true := by decide +kernel
#print axioms a0886
def t0887 : Ticket := .alt (.pack [(1,7,8),(2,6,8),(2,6,7),(0,3,6),(2,7,8),(1,6,8),(3,7,8),(0,3,8)]) (.cut 7 (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(2,7,8)])) (.pack [(0,3,8)])) (.pack [(2,6,8)]))
theorem a0887 : certify 1707211 t0887 = true := by decide +kernel
#print axioms a0887
def t0888 : Ticket := .pack [(2,6,7),(0,6,7),(0,1,6),(6,7,8)]
theorem a0888 : certify 1707243 t0888 = true := by decide +kernel
#print axioms a0888
def t0889 : Ticket := .pack [(0,6,7),(2,6,7),(6,7,8),(3,4,8)]
theorem a0889 : certify 1723595 t0889 = true := by decide +kernel
#print axioms a0889
def t0890 : Ticket := .pack [(6,7,8)]
theorem a0890 : certify 1723627 t0890 = true := by decide +kernel
#print axioms a0890
def t0891 : Ticket := .pack [(0,6,7),(3,7,8),(3,4,8),(3,4,7)]
theorem a0891 : certify 675023 t0891 = true := by decide +kernel
#print axioms a0891
def t0892 : Ticket := .pack [(0,6,7),(3,4,8)]
theorem a0892 : certify 675055 t0892 = true := by decide +kernel
#print axioms a0892
def t0893 : Ticket := .pack [(0,6,7),(3,7,8),(3,4,6),(0,3,5),(2,4,6),(0,2,5)]
theorem a0893 : certify 1199311 t0893 = true := by decide +kernel
#print axioms a0893
end Formal384b.Q13NineWord
