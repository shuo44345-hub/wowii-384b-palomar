module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t1018 : Ticket := .pack [(0,1,3),(2,6,8),(6,7,8)]
theorem a1018 : certify 1593210 t1018 = true := by decide +kernel
#print axioms a1018
def t1019 : Ticket := .pack [(1,3,6)]
theorem a1019 : certify 1593211 t1019 = true := by decide +kernel
#print axioms a1019
def t1020 : Ticket := .pack [(3,4,7),(1,2,7)]
theorem a1020 : certify 679311 t1020 = true := by decide +kernel
#print axioms a1020
def t1021 : Ticket := .pack [(3,4,8),(6,7,8)]
theorem a1021 : certify 679343 t1021 = true := by decide +kernel
#print axioms a1021
def t1022 : Ticket := .pack [(3,4,5),(1,2,5),(0,4,6),(0,7,8)]
theorem a1022 : certify 1187215 t1022 = true := by decide +kernel
#print axioms a1022
def t1023 : Ticket := .pack [(3,4,5),(1,2,5)]
theorem a1023 : certify 1187247 t1023 = true := by decide +kernel
#print axioms a1023
def t1024 : Ticket := .pack [(3,4,5),(1,2,5),(0,7,8)]
theorem a1024 : certify 1203599 t1024 = true := by decide +kernel
#print axioms a1024
def t1025 : Ticket := .pack [(3,4,5),(4,6,7)]
theorem a1025 : certify 1203631 t1025 = true := by decide +kernel
#print axioms a1025
end Formal384b.Q13NineWord
