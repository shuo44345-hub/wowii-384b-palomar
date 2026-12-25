module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0182 : Ticket := .pack [(0,2,5),(6,7,8),(1,4,6)]
theorem a0182 : certify 2087457 t0182 = true := by decide +kernel
#print axioms a0182
def t0183 : Ticket := .pack [(6,7,8)]
theorem a0183 : certify 2090544 t0183 = true := by decide +kernel
#print axioms a0183
def t0184 : Ticket := .pack [(1,4,6),(6,7,8)]
theorem a0184 : certify 2093601 t0184 = true := by decide +kernel
#print axioms a0184
def t0185 : Ticket := .pack [(6,7,8)]
theorem a0185 : certify 2094113 t0185 = true := by decide +kernel
#print axioms a0185
def t0186 : Ticket := .pack [(4,5,6),(3,7,8)]
theorem a0186 : certify 261944 t0186 = true := by decide +kernel
#print axioms a0186
def t0187 : Ticket := .pack [(4,5,6),(0,3,5),(0,1,2)]
theorem a0187 : certify 458424 t0187 = true := by decide +kernel
#print axioms a0187
def t0188 : Ticket := .pack [(4,5,6),(0,3,5),(0,1,2)]
theorem a0188 : certify 458672 t0188 = true := by decide +kernel
#print axioms a0188
def t0189 : Ticket := .pack [(3,5,6),(2,4,6),(0,2,3)]
theorem a0189 : certify 521464 t0189 = true := by decide +kernel
#print axioms a0189
end Formal384b.Q13NineWord
