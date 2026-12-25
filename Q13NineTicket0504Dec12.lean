module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0504 : Ticket := .pack [(6,7,8)]
theorem a0504 : certify 2097084 t0504 = true := by decide +kernel
#print axioms a0504
def t0505 : Ticket := .pack [(6,7,8)]
theorem a0505 : certify 2097144 t0505 = true := by decide +kernel
#print axioms a0505
def t0506 : Ticket := .pack [(6,7,8)]
theorem a0506 : certify 2095102 t0506 = true := by decide +kernel
#print axioms a0506
def t0507 : Ticket := .pack [(6,7,8)]
theorem a0507 : certify 2097148 t0507 = true := by decide +kernel
#print axioms a0507
def t0508 : Ticket := .pack [(6,7,8)]
theorem a0508 : certify 2097150 t0508 = true := by decide +kernel
#print axioms a0508
def t0509 : Ticket := .pack [(6,7,8)]
theorem a0509 : certify 2097151 t0509 = true := by decide +kernel
#print axioms a0509
end Formal384b.Q13NineWord
