module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0872 : Ticket := .pack [(6,7,8),(2,6,7),(3,6,7)]
theorem a0872 : certify 675051 t0872 = true := by decide +kernel
#print axioms a0872
def t0873 : Ticket := .alt (.pack [(2,7,8),(1,7,8),(0,6,8),(2,6,8),(0,2,8),(2,6,7),(0,6,7),(0,2,7)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.tie 3 4 2) (.tie 3 5 2)) (.pack [(0,6,8)])))) (.pack [(2,6,8),(2,6,7)])) (.pack [(0,2,8),(0,2,7)]))
theorem a0873 : certify 1068235 t0873 = true := by decide +kernel
#print axioms a0873
def t0874 : Ticket := .alt (.pack [(2,7,8),(3,4,6),(0,3,5),(1,7,8),(2,6,8),(0,2,8),(2,6,7),(0,2,7)]) (.cut 3 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 3 5 3) (.cut 4 (.tie 4 5 3) (.pack [(3,6,8)])))) (.alt (.pack [(3,4,6)]) (.cut 6 (.tie 3 6 3) (.pack [(2,7,8)])))) (.pack [(0,6,8),(4,6,7)]))
theorem a0874 : certify 1068267 t0874 = true := by decide +kernel
#print axioms a0874
def t0875 : Ticket := .alt (.pack [(1,7,8),(2,4,6),(0,3,5),(3,7,8),(2,7,8),(2,6,7),(0,3,7),(2,6,8),(0,3,8)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 2 (.alt (.tie 2 4 2) (.tie 2 5 2)) (.pack [(1,7,8)]))))) (.alt (.pack [(1,7,8),(2,7,8)]) (.cut 2 (.alt (.tie 2 4 2) (.tie 2 5 2)) (.pack [(1,7,8)])))))) (.alt (.pack [(0,3,5),(2,6,8),(2,6,7)]) (.cut 0 (.alt (.tie 0 5 2) (.alt (.tie 0 5 3) (.cut 3 (.alt (.tie 0 3 2) (.tie 3 5 2)) (.pack [(1,7,8)])))) (.pack [(3,7,8),(2,6,8),(2,6,7)]))))) (.alt (.pack [(2,4,6),(0,3,7),(0,3,8)]) (.cut 6 (.cut 2 (.alt (.tie 2 6 2) (.cut 4 (.alt (.tie 2 4 2) (.tie 4 6 3)) (.pack [(0,3,6)]))) (.pack [(1,7,8)])) (.pack [(2,7,8),(0,3,8),(0,3,7)]))))
theorem a0875 : certify 1182923 t0875 = true := by decide +kernel
#print axioms a0875
def t0876 : Ticket := .alt (.pack [(1,7,8),(2,6,8),(0,3,8),(3,7,8),(2,7,8),(2,6,7),(0,3,7)]) (.cut 5 (.cut 4 (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.tie 3 4 2) (.alt (.tie 3 4 3) (.cut 6 (.alt (.tie 3 6 5) (.tie 3 6 6)) (.pack [(2,7,8)])))) (.alt (.pack [(2,7,8)]) (.cut 2 (.tie 2 5 2) (.pack [(3,7,8)])))))) (.pack [(2,6,7),(2,6,8)])) (.pack [(0,3,7),(2,4,6)]))
theorem a0876 : certify 1182955 t0876 = true := by decide +kernel
#print axioms a0876
def t0877 : Ticket := .alt (.pack [(2,7,8),(0,6,8),(3,7,8),(0,6,7),(2,4,6),(6,7,8),(2,6,8)]) (.cut 3 (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.alt (.tie 3 5 3) (.cut 4 (.tie 4 5 2) (.pack [(2,6,8),(2,6,7)])))) (.alt (.pack [(2,4,6)]) (.cut 8 (.tie 3 8 3) (.pack [(0,6,7)])))) (.pack [(0,6,8)]))
theorem a0877 : certify 1199307 t0877 = true := by decide +kernel
#print axioms a0877
def t0878 : Ticket := .alt (.pack [(6,7,8),(0,6,7),(3,7,8),(2,4,6)]) (.cut 5 (.cut 4 (.tie 4 5 2) (.pack [(3,6,7)])) (.pack [(2,4,6)]))
theorem a0878 : certify 1199339 t0878 = true := by decide +kernel
#print axioms a0878
end Formal384b.Q13NineWord
