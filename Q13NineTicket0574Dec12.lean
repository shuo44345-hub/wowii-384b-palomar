module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0574 : Ticket := .pack [(6,7,8),(2,6,7),(2,4,8)]
theorem a0574 : certify 672867 t0574 = true := by decide +kernel
#print axioms a0574
def t0575 : Ticket := .alt (.pack [(2,6,8),(2,6,7),(0,1,6),(2,7,8),(1,6,8),(0,6,8),(2,5,8),(2,4,8),(2,3,8),(1,6,7),(0,6,7)]) (.cut 6 (.alt (.cap 0 [(6,1,0)]) (.cut 7 (.alt (.cap 0 [(7,1,0)]) (.alt (.tie 6 7 2) (.tie 6 7 3))) (.alt (.pack [(2,6,8)]) (.cut 8 (.tie 6 8 3) (.pack [(2,6,7)]))))) (.alt (.pack [(2,7,8)]) (.cut 2 (.alt (.cap 0 [(2,1,0)]) (.cut 1 (.alt (.cap 0 [(1,1,0)]) (.alt (.tie 1 2 2) (.tie 1 2 3))) (.alt (.pack [(2,5,6)]) (.cut 0 (.alt (.tie 0 2 2) (.tie 0 2 3)) (.alt (.pack [(2,5,6),(2,4,7),(2,3,7)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.tie 2 8 3)) (.alt (.pack [(2,6,7)]) (.cut 7 (.tie 2 7 3) (.pack [(2,6,8)]))))))))) (.alt (.pack [(1,5,6),(0,5,6)]) (.cut 1 (.cut 0 (.alt (.tie 0 1 2) (.tie 0 1 3)) (.alt (.pack [(1,5,6),(1,4,7),(1,3,7)]) (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.tie 1 8 3)) (.alt (.pack [(1,6,7)]) (.cut 7 (.tie 1 7 3) (.pack [(1,6,8)])))))) (.alt (.pack [(0,5,6),(0,4,7),(0,3,7)]) (.cut 0 (.cut 8 (.alt (.cap 0 [(8,1,0)]) (.tie 0 8 3)) (.alt (.pack [(0,6,7)]) (.cut 7 (.tie 0 7 3) (.pack [(0,6,8)])))) (.pack [(6,7,8)]))))))))
theorem a0575 : certify 1704003 t0575 = true := by decide +kernel
#print axioms a0575
def t0576 : Ticket := .pack [(0,7,8)]
theorem a0576 : certify 1704035 t0576 = true := by decide +kernel
#print axioms a0576
def t0577 : Ticket := .pack [(1,7,8),(2,6,8)]
theorem a0577 : certify 1705059 t0577 = true := by decide +kernel
#print axioms a0577
def t0578 : Ticket := .pack [(6,7,8)]
theorem a0578 : certify 1721443 t0578 = true := by decide +kernel
#print axioms a0578
def t0579 : Ticket := .pack [(6,7,8)]
theorem a0579 : certify 148580 t0579 = true := by decide +kernel
#print axioms a0579
def t0580 : Ticket := .pack [(6,7,8)]
theorem a0580 : certify 524356 t0580 = true := by decide +kernel
#print axioms a0580
def t0581 : Ticket := .pack [(6,7,8)]
theorem a0581 : certify 524388 t0581 = true := by decide +kernel
#print axioms a0581
end Formal384b.Q13NineWord
