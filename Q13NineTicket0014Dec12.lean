module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0014 : Ticket := .pack [(4,5,6),(5,6,7),(4,7,8),(2,4,8),(5,6,8),(2,4,7),(3,6,8),(3,6,7),(5,7,8)]
theorem a0014 : certify 912688 t0014 = true := by decide +kernel
#print axioms a0014
def t0015 : Ticket := .pack [(3,5,6),(4,7,8),(5,6,7),(2,3,6),(5,6,8),(3,4,7),(5,7,8)]
theorem a0015 : certify 914608 t0015 = true := by decide +kernel
#print axioms a0015
def t0016 : Ticket := .alt (.pack [(0,5,6),(0,2,8),(0,1,8),(2,7,8),(4,7,8),(1,7,8),(4,5,6),(5,6,7),(0,2,7),(0,2,6),(0,2,5),(0,1,7),(2,4,7),(2,3,7)]) (.cut 2 (.cut 1 (.alt (.alt (.tie 1 2 2) (.tie 1 2 3)) (.alt (.tie 1 2 4) (.cut 6 (.alt (.alt (.tie 1 6 4) (.tie 1 6 5)) (.alt (.tie 2 6 4) (.alt (.tie 2 6 5) (.cut 5 (.alt (.tie 1 5 4) (.tie 2 5 4)) (.pack [(0,2,6),(0,1,6)]))))) (.pack [(0,2,5),(0,5,7),(0,1,5),(0,5,8)])))) (.pack [(2,3,4),(0,2,8)])) (.pack [(1,3,4),(0,1,8)]))
theorem a0016 : certify 1009228 t0016 = true := by decide +kernel
#print axioms a0016
def t0017 : Ticket := .pack [(4,5,6),(5,6,7),(3,4,8),(3,4,7),(4,7,8),(2,4,7),(2,4,8)]
theorem a0017 : certify 1010472 t0017 = true := by decide +kernel
#print axioms a0017
def t0018 : Ticket := .pack [(5,6,7),(4,5,6),(1,3,5),(5,6,8),(1,5,6)]
theorem a0018 : certify 1010992 t0018 = true := by decide +kernel
#print axioms a0018
def t0019 : Ticket := .pack [(1,5,6),(4,7,8)]
theorem a0019 : certify 1012144 t0019 = true := by decide +kernel
#print axioms a0019
def t0020 : Ticket := .alt (.pack [(1,4,6),(5,6,7),(5,6,8),(3,4,8),(0,5,8),(3,4,7),(1,6,8),(1,4,8),(1,6,7),(1,4,7),(4,7,8)]) (.cut 8 (.cut 6 (.alt (.tie 6 8 5) (.cut 7 (.tie 6 7 5) (.pack [(5,6,8)]))) (.pack [(5,7,8)])) (.pack [(5,6,7)]))
theorem a0020 : certify 1012392 t0020 = true := by decide +kernel
#print axioms a0020
def t0021 : Ticket := .pack [(2,5,6),(4,7,8)]
theorem a0021 : certify 1023536 t0021 = true := by decide +kernel
#print axioms a0021
end Formal384b.Q13NineWord
