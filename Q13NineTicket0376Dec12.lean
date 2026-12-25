module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0376 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0376 : certify 753592 t0376 = true := by decide +kernel
#print axioms a0376
def t0377 : Ticket := .pack [(3,4,5),(4,5,8)]
theorem a0377 : certify 784244 t0377 = true := by decide +kernel
#print axioms a0377
def t0378 : Ticket := .pack [(3,4,5),(3,4,8)]
theorem a0378 : certify 1011564 t0378 = true := by decide +kernel
#print axioms a0378
def t0379 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0379 : certify 1015480 t0379 = true := by decide +kernel
#print axioms a0379
def t0380 : Ticket := .pack [(0,3,4),(5,6,7)]
theorem a0380 : certify 1015728 t0380 = true := by decide +kernel
#print axioms a0380
def t0381 : Ticket := .pack [(5,6,7)]
theorem a0381 : certify 1044280 t0381 = true := by decide +kernel
#print axioms a0381
def t0382 : Ticket := .pack [(1,4,6),(5,6,7)]
theorem a0382 : certify 1048113 t0382 = true := by decide +kernel
#print axioms a0382
def t0383 : Ticket := .pack [(5,6,7)]
theorem a0383 : certify 1048368 t0383 = true := by decide +kernel
#print axioms a0383
end Formal384b.Q13NineWord
