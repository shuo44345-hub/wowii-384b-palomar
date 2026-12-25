module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0558 : Ticket := .pack [(0,6,7),(3,7,8),(6,7,8)]
theorem a0558 : certify 1721351 t0558 = true := by decide +kernel
#print axioms a0558
def t0559 : Ticket := .pack [(6,7,8)]
theorem a0559 : certify 1721383 t0559 = true := by decide +kernel
#print axioms a0559
def t0560 : Ticket := .pack [(0,6,7),(4,7,8),(4,6,8),(4,6,7)]
theorem a0560 : certify 672783 t0560 = true := by decide +kernel
#print axioms a0560
def t0561 : Ticket := .pack [(0,6,7),(4,6,8),(6,7,8)]
theorem a0561 : certify 672815 t0561 = true := by decide +kernel
#print axioms a0561
def t0562 : Ticket := .pack [(0,6,7),(3,7,8),(4,6,8),(4,6,7)]
theorem a0562 : certify 1197071 t0562 = true := by decide +kernel
#print axioms a0562
def t0563 : Ticket := .pack [(0,6,7),(4,6,8),(6,7,8)]
theorem a0563 : certify 1197103 t0563 = true := by decide +kernel
#print axioms a0563
def t0564 : Ticket := .pack [(0,6,7),(4,7,8)]
theorem a0564 : certify 1721359 t0564 = true := by decide +kernel
#print axioms a0564
def t0565 : Ticket := .pack [(6,7,8)]
theorem a0565 : certify 1721391 t0565 = true := by decide +kernel
#print axioms a0565
end Formal384b.Q13NineWord
