module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0779 : Ticket := .alt (.pack [(0,7,8),(1,6,8),(1,4,8),(0,6,7),(2,3,6),(1,7,8),(0,6,8),(1,4,7),(1,4,5),(1,6,7),(0,1,6),(0,5,8),(0,5,7),(0,1,5)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 6 (.alt (.alt (.cap 0 [(6,1,0)]) (.tie 5 6 2)) (.alt (.tie 5 6 3) (.cut 1 (.alt (.tie 1 5 2) (.cut 0 (.alt (.tie 0 1 2) (.cut 4 (.tie 1 4 2) (.pack [(1,7,8)]))) (.alt (.pack [(1,7,8)]) (.cut 4 (.tie 1 4 2) (.pack [(1,7,8)]))))) (.pack [(0,7,8)])))) (.alt (.pack [(1,7,8),(0,7,8),(0,3,5),(0,2,5)]) (.cut 1 (.alt (.tie 1 5 2) (.cut 4 (.alt (.cap 0 [(4,1,0)]) (.alt (.tie 1 4 2) (.tie 4 5 3))) (.alt (.pack [(1,7,8),(0,3,5),(0,2,5)]) (.cut 3 (.tie 1 3 2) (.pack [(0,2,5)]))))) (.pack [(0,7,8)]))))) (.alt (.pack [(1,4,8),(0,1,6),(1,4,7),(2,3,6)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 7 (.alt (.tie 6 7 2) (.cut 3 (.alt (.tie 3 6 2) (.alt (.tie 3 7 3) (.cut 2 (.tie 2 6 2) (.pack [(1,6,8)])))) (.pack [(1,4,8),(0,6,7),(0,2,6)]))) (.pack [(0,1,6),(1,6,8),(2,3,6),(1,4,8)]))) (.alt (.pack [(1,7,8),(0,7,8)]) (.cut 4 (.cut 3 (.alt (.tie 3 4 2) (.cut 2 (.tie 2 4 2) (.pack [(3,4,7)]))) (.pack [(2,4,7),(1,4,7)])) (.pack [(0,1,5)]))))))
theorem a0779 : certify 1573071 t0779 = true := by decide +kernel
#print axioms a0779
def t0780 : Ticket := .pack [(0,7,8),(1,6,8),(1,7,8),(1,6,7),(1,4,5)]
theorem a0780 : certify 1573103 t0780 = true := by decide +kernel
#print axioms a0780
def t0781 : Ticket := .pack [(1,7,8),(0,7,8),(0,6,7),(0,6,8),(2,3,6),(1,4,5),(1,4,8)]
theorem a0781 : certify 1574095 t0781 = true := by decide +kernel
#print axioms a0781
def t0782 : Ticket := .pack [(0,7,8),(0,6,7),(1,4,8)]
theorem a0782 : certify 1574127 t0782 = true := by decide +kernel
#print axioms a0782
def t0783 : Ticket := .alt (.pack [(0,7,8),(1,6,8),(0,6,7),(2,3,6),(2,7,8),(0,6,8),(0,2,8),(1,7,8),(1,6,7),(0,5,8),(0,2,7),(0,5,7),(0,3,6),(0,2,5),(2,3,7),(1,4,5)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 1 (.alt (.tie 1 5 2) (.cut 0 (.alt (.tie 0 1 2) (.alt (.tie 0 5 2) (.cut 4 (.tie 1 4 2) (.pack [(1,7,8)])))) (.alt (.pack [(1,6,8)]) (.cut 4 (.tie 1 4 2) (.pack [(1,7,8)]))))) (.alt (.pack [(0,6,7),(0,7,8),(0,6,8)]) (.cut 6 (.tie 5 6 2) (.pack [(0,7,8)]))))) (.alt (.pack [(0,2,8),(0,3,6),(0,2,7),(1,4,6)]) (.cut 6 (.cut 7 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.cut 4 (.alt (.tie 4 6 2) (.tie 4 7 3)) (.pack [(2,3,6)])))) (.alt (.pack [(0,3,6)]) (.cut 4 (.tie 4 6 2) (.pack [(2,3,6)])))) (.pack [(1,7,8),(1,4,8),(1,4,7)]))))
theorem a0783 : certify 1589455 t0783 = true := by decide +kernel
#print axioms a0783
def t0784 : Ticket := .pack [(0,7,8),(1,6,7),(1,6,8),(6,7,8),(2,3,6),(1,7,8)]
theorem a0784 : certify 1589487 t0784 = true := by decide +kernel
#print axioms a0784
def t0785 : Ticket := .pack [(0,6,7),(0,6,8),(1,7,8),(2,3,6),(0,7,8),(2,3,8)]
theorem a0785 : certify 1590479 t0785 = true := by decide +kernel
#print axioms a0785
def t0786 : Ticket := .pack [(0,7,8),(1,6,8),(1,4,7)]
theorem a0786 : certify 1590511 t0786 = true := by decide +kernel
#print axioms a0786
end Formal384b.Q13NineWord
