module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0340 : Ticket := .alt (.pack [(2,5,6),(4,6,8),(4,6,7),(2,6,8),(6,7,8),(2,6,7),(2,5,8),(5,7,8),(2,5,7),(3,5,8),(3,5,7),(3,4,6)]) (.cut 7 (.cut 2 (.alt (.tie 2 7 3) (.cut 4 (.alt (.alt (.tie 2 4 3) (.tie 2 4 4)) (.alt (.tie 4 7 3) (.cut 3 (.tie 2 3 3) (.pack [(2,5,8)])))) (.alt (.pack [(2,6,8),(6,7,8)]) (.cut 3 (.alt (.tie 2 3 3) (.tie 3 7 3)) (.pack [(0,1,2)]))))) (.alt (.pack [(5,6,7),(6,7,8),(5,7,8),(5,6,8)]) (.cut 8 (.tie 7 8 3) (.pack [(5,6,7)])))) (.alt (.pack [(2,5,6),(2,6,8),(2,5,8),(4,6,8)]) (.cut 8 (.cut 2 (.cut 4 (.alt (.tie 2 4 3) (.tie 4 8 4)) (.alt (.pack [(2,6,8)]) (.cut 3 (.tie 2 3 3) (.pack [(2,5,8)])))) (.pack [(5,6,7)])) (.pack [(2,5,6)]))))
theorem a0340 : certify 1482288 t0340 = true := by decide +kernel
#print axioms a0340
def t0341 : Ticket := .alt (.pack [(6,7,8),(5,7,8),(5,6,8),(5,6,7),(4,5,8),(3,6,8),(4,5,7),(3,6,7),(2,4,6)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.cut 4 (.alt (.tie 1 4 2) (.tie 2 4 2)) (.pack [(6,7,8),(5,6,8),(5,6,7)]))) (.pack [(3,5,6)])) (.pack [(4,5,6)]))
theorem a0341 : certify 1486128 t0341 = true := by decide +kernel
#print axioms a0341
def t0342 : Ticket := .alt (.pack [(4,6,8),(4,6,7),(1,5,7),(1,5,8),(5,7,8),(5,6,7),(2,6,7),(2,6,8),(6,7,8),(5,6,8),(3,5,8),(3,5,7),(2,3,6),(1,4,5)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 2 2) (.alt (.tie 0 2 3) (.cut 4 (.alt (.tie 0 4 3) (.tie 2 4 2)) (.pack [(6,7,8),(5,6,8),(5,6,7)]))))) (.pack [(2,3,6),(1,4,5)])))) (.pack [(4,5,6),(0,2,3)])) (.pack [(3,5,6),(0,1,4)]))
theorem a0342 : certify 1488048 t0342 = true := by decide +kernel
#print axioms a0342
def t0343 : Ticket := .pack [(4,5,6),(4,6,7),(5,6,7),(6,7,8),(0,1,4),(3,4,6)]
theorem a0343 : certify 1496624 t0343 = true := by decide +kernel
#print axioms a0343
def t0344 : Ticket := .pack [(5,6,7),(4,5,6),(4,6,8)]
theorem a0344 : certify 1500720 t0344 = true := by decide +kernel
#print axioms a0344
def t0345 : Ticket := .alt (.pack [(5,7,8),(4,6,8),(4,6,7),(0,3,4),(6,7,8),(2,6,8),(2,6,7),(2,4,6),(4,7,8)]) (.cut 2 (.cut 0 (.alt (.tie 0 2 2) (.cut 1 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 1 2 2) (.cut 4 (.alt (.tie 0 4 3) (.tie 2 4 2)) (.pack [(2,6,7),(2,6,8)])))) (.alt (.pack [(0,3,4),(2,5,8)]) (.cut 8 (.tie 2 8 3) (.pack [(0,3,4)]))))) (.pack [(3,4,6),(1,2,5)])) (.pack [(5,7,8),(6,7,8),(5,6,7)]))
theorem a0345 : certify 1514800 t0345 = true := by decide +kernel
#print axioms a0345
def t0346 : Ticket := .pack [(2,4,6),(5,7,8),(5,6,7)]
theorem a0346 : certify 1518888 t0346 = true := by decide +kernel
#print axioms a0346
def t0347 : Ticket := .alt (.pack [(3,4,8),(4,6,7),(4,6,8),(5,6,7),(2,6,8),(2,6,7),(6,7,8),(1,4,5),(5,6,8),(5,7,8),(3,4,7),(1,4,8),(1,5,7),(3,7,8),(3,4,6),(1,4,7),(0,2,3)]) (.cut 2 (.cut 1 (.alt (.tie 1 2 2) (.alt (.tie 1 2 3) (.cut 0 (.alt (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.tie 0 2 2) (.alt (.tie 0 2 3) (.cut 3 (.alt (.alt (.tie 0 3 2) (.tie 1 3 2)) (.alt (.tie 2 3 3) (.cut 5 (.tie 0 5 4) (.pack [(1,4,8),(1,4,7)])))) (.alt (.pack [(2,6,8),(2,6,7)]) (.cut 5 (.tie 0 5 4) (.pack [(0,1,2)]))))))) (.alt (.pack [(1,4,5),(1,5,7),(1,5,8),(2,3,8)]) (.cut 8 (.tie 2 8 3) (.pack [(1,5,7)])))))) (.pack [(0,2,3),(4,5,6),(5,7,8)])) (.pack [(3,4,6),(1,4,6),(4,6,8),(3,4,8)]))
theorem a0347 : certify 1520808 t0347 = true := by decide +kernel
#print axioms a0347
end Formal384b.Q13NineWord
