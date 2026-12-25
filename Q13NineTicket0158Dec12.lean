module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0158 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0158 : certify 1990296 t0158 = true := by decide +kernel
#print axioms a0158
def t0159 : Ticket := .pack [(3,4,5),(0,1,2)]
theorem a0159 : certify 1990420 t0159 = true := by decide +kernel
#print axioms a0159
def t0160 : Ticket := .pack [(2,3,5),(0,1,4)]
theorem a0160 : certify 2020948 t0160 = true := by decide +kernel
#print axioms a0160
def t0161 : Ticket := .pack [(0,3,6),(3,5,7),(0,6,7),(0,4,6),(1,2,7),(4,5,8)]
theorem a0161 : certify 2022929 t0161 = true := by decide +kernel
#print axioms a0161
def t0162 : Ticket := .pack [(6,7,8)]
theorem a0162 : certify 2022960 t0162 = true := by decide +kernel
#print axioms a0162
def t0163 : Ticket := .pack [(1,2,3),(0,4,5)]
theorem a0163 : certify 2025222 t0163 = true := by decide +kernel
#print axioms a0163
def t0164 : Ticket := .pack [(6,7,8)]
theorem a0164 : certify 2026800 t0164 = true := by decide +kernel
#print axioms a0164
def t0165 : Ticket := .pack [(6,7,8)]
theorem a0165 : certify 2028720 t0165 = true := by decide +kernel
#print axioms a0165
end Formal384b.Q13NineWord
