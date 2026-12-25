module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0550 : Ticket := .pack [(2,7,8),(0,6,7),(1,7,8),(3,6,8)]
theorem a0550 : certify 541703 t0550 = true := by decide +kernel
#print axioms a0550
def t0551 : Ticket := .pack [(6,7,8),(3,6,8),(2,6,8),(1,6,8)]
theorem a0551 : certify 541735 t0551 = true := by decide +kernel
#print axioms a0551
def t0552 : Ticket := .pack [(0,6,7),(3,7,8),(0,4,7),(3,6,7),(3,6,8)]
theorem a0552 : certify 672775 t0552 = true := by decide +kernel
#print axioms a0552
def t0553 : Ticket := .pack [(6,7,8),(3,6,8)]
theorem a0553 : certify 672807 t0553 = true := by decide +kernel
#print axioms a0553
def t0554 : Ticket := .pack [(1,7,8)]
theorem a0554 : certify 1573895 t0554 = true := by decide +kernel
#print axioms a0554
def t0555 : Ticket := .pack [(6,7,8)]
theorem a0555 : certify 1573927 t0555 = true := by decide +kernel
#print axioms a0555
def t0556 : Ticket := .pack [(2,7,8),(0,6,7),(1,7,8)]
theorem a0556 : certify 1590279 t0556 = true := by decide +kernel
#print axioms a0556
def t0557 : Ticket := .pack [(6,7,8),(3,6,8)]
theorem a0557 : certify 1590311 t0557 = true := by decide +kernel
#print axioms a0557
end Formal384b.Q13NineWord
