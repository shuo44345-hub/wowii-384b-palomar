module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0896 : Ticket := .alt (.pack [(0,7,8),(3,6,7),(2,6,7),(1,6,7),(3,7,8),(3,6,8),(2,7,8),(2,6,8),(1,7,8),(1,6,8)]) (.cut 8 (.cut 7 (.tie 7 8 3) (.pack [(3,6,8),(2,6,8),(1,6,8)])) (.pack [(3,6,7),(2,6,7),(1,6,7)]))
theorem a0896 : certify 1575151 t0896 = true := by decide +kernel
#print axioms a0896
def t0897 : Ticket := .alt (.pack [(1,7,8),(0,7,8),(0,6,7),(0,3,6),(3,7,8),(0,6,8),(2,7,8),(3,6,8),(2,6,8),(2,3,6),(3,6,7),(2,6,7),(0,1,7),(0,2,6)]) (.cut 5 (.cut 0 (.alt (.tie 0 5 3) (.cut 3 (.alt (.tie 0 3 3) (.alt (.tie 3 5 3) (.cut 2 (.alt (.alt (.tie 0 2 3) (.alt (.tie 2 3 3) (.tie 2 3 4))) (.alt (.tie 2 3 5) (.alt (.tie 2 5 3) (.cut 7 (.alt (.tie 5 7 2) (.cut 4 (.tie 4 5 2) (.pack [(0,1,5)]))) (.pack [(3,6,8),(2,6,8)]))))) (.alt (.pack [(3,6,8),(0,6,8),(0,7,8)]) (.cut 7 (.alt (.tie 0 7 3) (.alt (.tie 5 7 2) (.cut 4 (.tie 4 5 2) (.pack [(3,7,8)])))) (.pack [(0,6,8),(3,6,8)])))))) (.alt (.pack [(2,6,8),(0,6,8),(2,6,7),(0,7,8)]) (.cut 2 (.alt (.tie 0 2 3) (.cut 7 (.alt (.tie 0 7 3) (.alt (.tie 5 7 2) (.cut 4 (.tie 4 5 2) (.pack [(2,7,8)])))) (.pack [(0,6,8),(2,6,8)]))) (.pack [(1,4,5),(0,5,6)]))))) (.alt (.pack [(3,6,7),(2,6,7),(3,7,8),(3,6,8),(2,7,8),(2,6,8)]) (.cut 3 (.alt (.tie 3 5 3) (.cut 2 (.alt (.tie 2 3 3) (.alt (.tie 2 5 3) (.cut 7 (.alt (.tie 5 7 2) (.cut 4 (.tie 4 5 2) (.pack [(0,1,5)]))) (.pack [(3,6,8),(2,6,8)])))) (.alt (.pack [(3,6,8),(3,6,7)]) (.cut 4 (.alt (.tie 3 4 3) (.tie 4 5 2)) (.pack [(3,5,6)]))))) (.alt (.pack [(2,6,8),(2,6,7)]) (.cut 7 (.alt (.tie 5 7 2) (.cut 4 (.tie 4 5 2) (.pack [(2,7,8)]))) (.pack [(2,6,8)])))))) (.alt (.pack [(0,1,7),(0,3,6),(0,2,6)]) (.cut 8 (.cut 7 (.tie 7 8 5) (.pack [(0,1,8)])) (.pack [(0,1,7)]))))
theorem a0897 : certify 1576143 t0897 = true := by decide +kernel
#print axioms a0897
def t0898 : Ticket := .pack [(0,7,8),(3,6,7),(2,6,7),(6,7,8),(3,7,8),(3,6,8),(2,7,8),(2,6,8)]
theorem a0898 : certify 1576175 t0898 = true := by decide +kernel
#print axioms a0898
def t0899 : Ticket := .alt (.pack [(0,6,8),(0,6,7),(3,6,7),(3,6,8),(2,7,8),(0,7,8),(3,7,8),(3,4,8),(0,2,8)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.tie 4 5 3)) (.pack [(0,2,5)])) (.pack [(0,2,8)]))
theorem a0899 : certify 1592527 t0899 = true := by decide +kernel
#print axioms a0899
def t0900 : Ticket := .pack [(3,6,7),(3,6,8),(3,4,6)]
theorem a0900 : certify 1592559 t0900 = true := by decide +kernel
#print axioms a0900
def t0901 : Ticket := .pack [(0,6,7),(3,4,8),(3,4,7)]
theorem a0901 : certify 1723599 t0901 = true := by decide +kernel
#print axioms a0901
def t0902 : Ticket := .pack [(6,7,8)]
theorem a0902 : certify 1723631 t0902 = true := by decide +kernel
#print axioms a0902
def t0903 : Ticket := .pack [(0,6,7),(3,4,8),(1,2,8),(0,5,6),(0,6,8)]
theorem a0903 : certify 675087 t0903 = true := by decide +kernel
#print axioms a0903
end Formal384b.Q13NineWord
