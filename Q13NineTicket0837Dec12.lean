module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0837 : Ticket := .alt (.pack [(3,6,8),(3,6,7),(2,6,8),(2,6,7),(6,7,8),(1,7,8),(3,4,8),(1,4,7),(0,1,8),(0,1,7),(1,4,8),(2,4,8),(0,3,8),(0,2,8),(3,4,7),(2,4,7),(0,3,7),(0,2,7)]) (.cut 3 (.alt (.cap 0 [(3,1,0)]) (.cut 2 (.alt (.alt (.cap 0 [(2,1,0)]) (.tie 2 3 2)) (.alt (.tie 2 3 3) (.cut 4 (.alt (.alt (.tie 2 4 2) (.tie 2 4 3)) (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 0 (.tie 0 4 2) (.pack [(1,6,8),(3,6,7),(2,6,7),(1,4,7)]))))) (.pack [(3,6,8),(0,1,7),(3,6,7),(2,6,7),(2,6,8)])))) (.alt (.pack [(3,6,7),(3,6,8),(6,7,8),(3,4,6),(0,3,6)]) (.cut 4 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 0 (.tie 0 4 2) (.pack [(3,6,7),(2,6,8),(2,4,7),(3,4,8)])))) (.alt (.pack [(3,6,7),(3,6,8),(0,1,7),(2,6,8),(0,3,8)]) (.cut 7 (.tie 3 7 3) (.pack [(3,6,8)]))))))) (.alt (.pack [(2,6,7),(2,6,8),(6,7,8),(2,4,6),(0,2,6)]) (.cut 4 (.cut 0 (.alt (.tie 0 4 2) (.tie 0 4 3)) (.alt (.pack [(2,6,7),(2,6,8),(1,4,7),(3,6,8),(3,4,8)]) (.cut 7 (.tie 4 7 3) (.pack [(2,6,8)])))) (.alt (.pack [(2,6,7),(2,6,8),(0,1,7),(3,6,8),(0,3,8)]) (.cut 8 (.cut 6 (.tie 6 8 4) (.pack [(0,3,7)])) (.pack [(0,1,7)]))))))
theorem a0837 : certify 1576168 t0837 = true := by decide +kernel
#print axioms a0837
def t0838 : Ticket := .alt (.pack [(6,7,8),(3,6,7),(3,6,8),(3,4,6),(2,4,8),(2,4,7),(0,1,8),(0,1,7)]) (.cut 8 (.cut 6 (.alt (.tie 6 8 2) (.cut 7 (.tie 6 7 2) (.pack [(3,4,6)]))) (.pack [(2,7,8)])) (.pack [(3,6,7),(3,4,6)]))
theorem a0838 : certify 1592552 t0838 = true := by decide +kernel
#print axioms a0838
def t0839 : Ticket := .pack [(6,7,8)]
theorem a0839 : certify 1723624 t0839 = true := by decide +kernel
#print axioms a0839
def t0840 : Ticket := .alt (.pack [(1,6,8),(1,6,7),(2,4,8),(0,3,8),(3,6,8),(1,4,8),(0,2,8),(1,2,4),(0,3,6),(0,2,7),(6,7,8),(3,6,7),(2,7,8),(2,4,7),(1,7,8),(1,4,7),(0,7,8),(0,3,7)]) (.cut 4 (.cut 3 (.tie 3 4 3) (.pack [(0,6,8),(0,6,7)])) (.pack [(1,2,8),(1,2,7)]))
theorem a0840 : certify 542953 t0840 = true := by decide +kernel
#print axioms a0840
def t0841 : Ticket := .pack [(0,2,8),(0,2,7),(3,6,7),(1,4,7),(1,6,8),(3,6,8),(1,4,8),(6,7,8),(2,4,8),(2,4,7)]
theorem a0841 : certify 543977 t0841 = true := by decide +kernel
#print axioms a0841
def t0842 : Ticket := .alt (.pack [(1,6,8),(1,6,7),(3,7,8),(1,3,4),(0,2,8),(1,4,7),(0,6,7),(3,4,8),(0,3,7),(2,7,8),(2,4,7),(1,4,8),(0,6,8),(0,2,6),(2,4,8),(0,3,8)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.cut 8 (.alt (.tie 7 8 2) (.alt (.tie 7 8 4) (.cut 3 (.alt (.alt (.tie 3 7 2) (.tie 3 7 3)) (.alt (.tie 3 8 3) (.alt (.tie 3 8 5) (.cut 2 (.tie 2 7 2) (.pack [(3,4,8),(3,4,7)]))))) (.alt (.pack [(2,4,8),(0,6,7)]) (.cut 2 (.tie 2 7 2) (.pack [(3,4,8),(0,6,7)])))))) (.alt (.pack [(1,6,7),(3,4,7),(2,4,7),(0,3,7),(0,2,7)]) (.cut 3 (.tie 3 7 3) (.pack [(2,4,8)]))))) (.alt (.pack [(1,6,8),(3,4,8),(2,4,8),(0,3,8),(0,2,8)]) (.cut 3 (.cut 2 (.alt (.tie 2 3 2) (.tie 2 3 3)) (.pack [(3,4,8)])) (.pack [(2,4,8)]))))
theorem a0842 : certify 673993 t0842 = true := by decide +kernel
#print axioms a0842
def t0843 : Ticket := .alt (.pack [(1,6,7),(0,3,8),(0,2,8),(6,7,8),(1,6,8),(0,3,7),(3,6,7),(3,6,8),(1,2,4),(0,6,7),(3,7,8),(3,4,8),(3,4,7),(1,3,4)]) (.cut 8 (.cut 4 (.alt (.tie 4 8 2) (.alt (.tie 4 8 3) (.cut 7 (.alt (.tie 4 7 2) (.alt (.tie 7 8 2) (.cut 3 (.alt (.alt (.tie 3 4 3) (.tie 3 7 2)) (.alt (.tie 3 8 4) (.cut 2 (.tie 2 7 2) (.pack [(6,7,8)])))) (.alt (.pack [(0,6,7)]) (.cut 2 (.tie 2 7 2) (.pack [(0,6,7)])))))) (.pack [(1,6,8)])))) (.alt (.pack [(1,5,6),(0,3,7)]) (.cut 7 (.tie 7 8 2) (.pack [(1,6,8)])))) (.pack [(3,4,7),(2,4,7),(3,6,7),(2,6,7),(0,6,7)]))
theorem a0843 : certify 674025 t0843 = true := by decide +kernel
#print axioms a0843
def t0844 : Ticket := .alt (.pack [(1,6,7),(1,4,7),(1,7,8),(6,7,8),(1,6,8),(0,6,8),(3,6,8),(3,7,8),(2,7,8),(3,4,8),(2,4,8),(1,3,4),(0,3,8),(0,2,8)]) (.cut 6 (.cut 1 (.tie 1 6 3) (.pack [(6,7,8),(3,4,8),(2,4,8)])) (.pack [(1,7,8),(0,3,8),(0,2,8)]))
theorem a0844 : certify 675017 t0844 = true := by decide +kernel
#print axioms a0844
end Formal384b.Q13NineWord
