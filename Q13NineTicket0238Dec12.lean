module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0238 : Ticket := .pack [(6,7,8)]
theorem a0238 : certify 2020980 t0238 = true := by decide +kernel
#print axioms a0238
def t0239 : Ticket := .pack [(6,7,8)]
theorem a0239 : certify 2022961 t0239 = true := by decide +kernel
#print axioms a0239
def t0240 : Ticket := .pack [(6,7,8)]
theorem a0240 : certify 2027312 t0240 = true := by decide +kernel
#print axioms a0240
def t0241 : Ticket := .pack [(0,3,4),(6,7,8)]
theorem a0241 : certify 2047408 t0241 = true := by decide +kernel
#print axioms a0241
def t0242 : Ticket := .pack [(3,4,6),(6,7,8)]
theorem a0242 : certify 2047656 t0242 = true := by decide +kernel
#print axioms a0242
def t0243 : Ticket := .pack [(3,4,6),(6,7,8)]
theorem a0243 : certify 2060044 t0243 = true := by decide +kernel
#print axioms a0243
def t0244 : Ticket := .pack [(6,7,8)]
theorem a0244 : certify 2060072 t0244 = true := by decide +kernel
#print axioms a0244
def t0245 : Ticket := .pack [(6,7,8)]
theorem a0245 : certify 2060080 t0245 = true := by decide +kernel
#print axioms a0245
end Formal384b.Q13NineWord
