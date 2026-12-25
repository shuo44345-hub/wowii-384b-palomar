module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0662 : Ticket := .pack [(6,7,8),(0,7,8),(0,6,8),(0,6,7)]
theorem a0662 : certify 1196141 t0662 = true := by decide +kernel
#print axioms a0662
def t0663 : Ticket := .pack [(1,7,8),(6,7,8),(0,6,7),(1,4,6),(0,6,8)]
theorem a0663 : certify 1197133 t0663 = true := by decide +kernel
#print axioms a0663
def t0664 : Ticket := .pack [(6,7,8),(0,6,7),(4,6,8)]
theorem a0664 : certify 1197165 t0664 = true := by decide +kernel
#print axioms a0664
def t0665 : Ticket := .alt (.pack [(1,6,8),(1,6,7),(0,2,6),(0,5,8),(0,7,8),(4,7,8),(0,6,7),(2,3,8),(1,3,7),(1,4,7),(0,5,7),(1,4,8),(0,6,8),(1,5,6),(1,3,8)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.tie 1 2 2)) (.alt (.pack [(0,5,8),(0,4,8)]) (.cut 4 (.tie 1 4 2) (.pack [(1,3,7)]))))) (.alt (.pack [(4,7,8),(3,7,8)]) (.cut 6 (.cut 7 (.alt (.tie 6 7 3) (.cut 8 (.tie 6 8 3) (.pack [(1,6,7)]))) (.alt (.pack [(1,6,8)]) (.cut 8 (.tie 6 8 3) (.pack [(1,6,7)])))) (.pack [(1,7,8)]))))
theorem a0665 : certify 1704013 t0665 = true := by decide +kernel
#print axioms a0665
def t0666 : Ticket := .pack [(0,7,8),(1,6,8),(1,6,7),(0,5,8),(6,7,8),(2,6,8)]
theorem a0666 : certify 1704045 t0666 = true := by decide +kernel
#print axioms a0666
def t0667 : Ticket := .pack [(1,7,8),(6,7,8),(1,6,8),(1,6,7)]
theorem a0667 : certify 1705037 t0667 = true := by decide +kernel
#print axioms a0667
def t0668 : Ticket := .pack [(6,7,8),(1,6,8)]
theorem a0668 : certify 1705069 t0668 = true := by decide +kernel
#print axioms a0668
def t0669 : Ticket := .alt (.pack [(0,6,7),(1,6,7),(0,2,6),(1,6,8),(6,7,8),(0,5,8),(0,6,8),(0,2,8),(4,7,8),(1,7,8),(0,2,7)]) (.cut 7 (.cut 6 (.alt (.tie 6 7 2) (.alt (.tie 6 7 3) (.tie 6 7 4))) (.pack [(1,7,8)])) (.pack [(1,6,8)]))
theorem a0669 : certify 1720397 t0669 = true := by decide +kernel
#print axioms a0669
end Formal384b.Q13NineWord
