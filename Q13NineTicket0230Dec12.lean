module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0230 : Ticket := .pack [(6,7,8)]
theorem a0230 : certify 1834288 t0230 = true := by decide +kernel
#print axioms a0230
def t0231 : Ticket := .pack [(3,4,6),(4,5,7)]
theorem a0231 : certify 1896120 t0231 = true := by decide +kernel
#print axioms a0231
def t0232 : Ticket := .pack [(3,4,6),(5,6,7)]
theorem a0232 : certify 1924792 t0232 = true := by decide +kernel
#print axioms a0232
def t0233 : Ticket := .pack [(2,3,6),(5,6,7)]
theorem a0233 : certify 1955444 t0233 = true := by decide +kernel
#print axioms a0233
def t0234 : Ticket := .pack [(1,3,6),(5,6,7)]
theorem a0234 : certify 1957425 t0234 = true := by decide +kernel
#print axioms a0234
def t0235 : Ticket := .pack [(4,5,6)]
theorem a0235 : certify 1957680 t0235 = true := by decide +kernel
#print axioms a0235
def t0236 : Ticket := .pack [(3,5,6)]
theorem a0236 : certify 1963812 t0236 = true := by decide +kernel
#print axioms a0236
def t0237 : Ticket := .pack [(6,7,8)]
theorem a0237 : certify 1990328 t0237 = true := by decide +kernel
#print axioms a0237
end Formal384b.Q13NineWord
