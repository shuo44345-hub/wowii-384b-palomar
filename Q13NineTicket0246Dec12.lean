module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0246 : Ticket := .pack [(6,7,8)]
theorem a0246 : certify 2062116 t0246 = true := by decide +kernel
#print axioms a0246
def t0247 : Ticket := .pack [(0,3,4),(6,7,8)]
theorem a0247 : certify 2062768 t0247 = true := by decide +kernel
#print axioms a0247
def t0248 : Ticket := .pack [(1,4,6),(5,6,7)]
theorem a0248 : certify 2063016 t0248 = true := by decide +kernel
#print axioms a0248
def t0249 : Ticket := .pack [(2,4,5),(0,1,3)]
theorem a0249 : certify 2067826 t0249 = true := by decide +kernel
#print axioms a0249
def t0250 : Ticket := .pack [(1,4,5),(0,2,5)]
theorem a0250 : certify 2071665 t0250 = true := by decide +kernel
#print axioms a0250
def t0251 : Ticket := .pack [(0,2,6),(4,6,7)]
theorem a0251 : certify 2072176 t0251 = true := by decide +kernel
#print axioms a0251
def t0252 : Ticket := .pack [(0,2,4),(5,7,8)]
theorem a0252 : certify 2076016 t0252 = true := by decide +kernel
#print axioms a0252
def t0253 : Ticket := .pack [(2,4,6),(5,6,7)]
theorem a0253 : certify 2076264 t0253 = true := by decide +kernel
#print axioms a0253
end Formal384b.Q13NineWord
