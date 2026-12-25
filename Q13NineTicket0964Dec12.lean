module

public import Q13NineWordOrderDec12

@[expose] public section
namespace Formal384b.Q13NineWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
def t0964 : Ticket := .alt (.pack [(0,7,8),(0,6,7),(1,6,7),(2,7,8),(1,7,8),(1,6,8),(1,3,5)]) (.cut 5 (.cut 3 (.alt (.tie 3 5 2) (.cut 2 (.alt (.tie 2 5 2) (.cut 4 (.alt (.tie 2 4 2) (.cut 0 (.tie 0 4 4) (.pack [(2,7,8)]))) (.pack [(2,6,7)]))) (.pack [(1,6,7)]))) (.pack [(0,1,5)])) (.pack [(0,1,6)]))
theorem a0964 : certify 1182063 t0964 = true := by decide +kernel
#print axioms a0964
def t0965 : Ticket := .alt (.pack [(0,7,8),(1,7,8),(0,6,7),(0,6,8),(2,4,6),(2,7,8),(1,3,5),(0,1,6),(1,3,7)]) (.cut 5 (.cut 2 (.alt (.tie 2 5 2) (.alt (.tie 2 5 3) (.cut 4 (.alt (.alt (.tie 2 4 2) (.tie 2 4 3)) (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.tie 3 4 3) (.tie 3 4 4)) (.alt (.tie 3 5 2) (.cut 1 (.tie 1 2 2) (.pack [(2,7,8)])))) (.pack [(0,1,5)]))))) (.alt (.pack [(1,3,5),(2,6,8)]) (.cut 8 (.tie 2 8 3) (.pack [(1,3,5)])))))) (.alt (.pack [(0,6,8),(0,6,7),(0,7,8)]) (.cut 4 (.tie 4 5 2) (.pack [(2,6,8)])))) (.pack [(1,3,8),(1,3,7),(2,4,6)]))
theorem a0965 : certify 1183055 t0965 = true := by decide +kernel
#print axioms a0965
def t0966 : Ticket := .alt (.pack [(0,7,8),(0,6,7),(2,7,8),(2,4,6)]) (.cut 5 (.cut 2 (.alt (.tie 2 5 2) (.cut 4 (.alt (.tie 2 4 2) (.cut 3 (.cut 0 (.tie 0 3 5) (.pack [(2,7,8)])) (.pack [(0,1,5)]))) (.pack [(2,6,7)]))) (.pack [(1,6,7)])) (.pack [(1,3,7)]))
theorem a0966 : certify 1183087 t0966 = true := by decide +kernel
#print axioms a0966
def t0967 : Ticket := .alt (.pack [(0,6,7),(0,6,8),(2,4,6),(0,7,8),(1,6,8),(1,6,7),(1,3,8),(1,7,8),(1,3,7),(1,3,5),(0,1,6),(2,7,8),(4,6,8),(4,6,7),(2,4,7)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 3 (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 4 (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 4 5 2) (.alt (.tie 4 5 3) (.cut 1 (.alt (.alt (.tie 1 3 2) (.tie 1 3 4)) (.alt (.tie 1 4 2) (.tie 1 5 2))) (.alt (.pack [(0,6,8),(4,6,8)]) (.cut 8 (.tie 4 8 3) (.pack [(0,6,7)]))))))) (.alt (.pack [(1,3,5),(0,2,5),(2,7,8)]) (.cut 1 (.tie 1 5 2) (.pack [(2,7,8)])))))) (.alt (.pack [(2,4,5),(1,6,8)]) (.cut 7 (.tie 5 7 2) (.pack [(2,4,5)]))))) (.alt (.pack [(2,4,6),(1,3,8),(2,4,7),(1,3,7)]) (.cut 8 (.cut 6 (.cut 4 (.tie 4 6 2) (.pack [(1,3,6)])) (.pack [(3,4,8)])) (.pack [(2,4,6)]))))
theorem a0967 : certify 1198415 t0967 = true := by decide +kernel
#print axioms a0967
def t0968 : Ticket := .pack [(0,7,8),(0,6,7),(1,6,8),(6,7,8),(1,7,8),(1,6,7)]
theorem a0968 : certify 1198447 t0968 = true := by decide +kernel
#print axioms a0968
def t0969 : Ticket := .pack [(0,6,7),(0,6,8),(3,4,6),(0,7,8),(0,1,6)]
theorem a0969 : certify 1199439 t0969 = true := by decide +kernel
#print axioms a0969
def t0970 : Ticket := .pack [(0,7,8),(0,6,7),(3,4,6)]
theorem a0970 : certify 1199471 t0970 = true := by decide +kernel
#print axioms a0970
def t0971 : Ticket := .alt (.pack [(0,7,8),(1,2,6),(2,6,8),(1,6,8),(2,4,6),(0,6,7),(1,3,6),(0,6,8),(2,7,8),(1,7,8),(2,4,5),(1,3,5),(2,6,7),(1,6,7),(2,4,8),(0,5,8),(4,7,8),(0,2,5),(0,1,5)]) (.cut 5 (.alt (.cap 0 [(5,1,0)]) (.cut 4 (.alt (.alt (.cap 0 [(4,1,0)]) (.tie 4 5 2)) (.alt (.tie 4 5 3) (.cut 3 (.alt (.alt (.alt (.tie 3 4 2) (.tie 3 4 3)) (.alt (.tie 3 4 4) (.tie 3 4 5))) (.alt (.alt (.tie 3 4 6) (.tie 3 5 2)) (.alt (.tie 3 5 3) (.cut 0 (.alt (.alt (.alt (.tie 0 3 3) (.tie 0 3 5)) (.alt (.tie 0 3 6) (.tie 0 4 3))) (.alt (.alt (.tie 0 4 5) (.tie 0 4 6)) (.alt (.tie 0 5 3) (.cut 2 (.alt (.alt (.tie 2 3 2) (.tie 2 4 2)) (.alt (.tie 2 4 4) (.alt (.tie 2 4 5) (.tie 2 5 2)))) (.alt (.pack [(1,7,8)]) (.cut 1 (.alt (.tie 1 3 2) (.tie 1 5 2)) (.pack [(3,4,5)]))))))) (.alt (.pack [(2,7,8),(1,7,8),(2,6,7),(1,6,7),(2,6,8),(1,6,8)]) (.cut 2 (.alt (.alt (.tie 2 3 2) (.alt (.tie 2 4 2) (.tie 2 4 4))) (.alt (.tie 2 4 5) (.alt (.tie 2 5 2) (.tie 2 5 3)))) (.alt (.pack [(1,6,7),(1,6,8)]) (.cut 1 (.tie 1 5 2) (.pack [(3,4,5)]))))))))) (.alt (.pack [(2,4,5),(1,7,8)]) (.cut 2 (.alt (.tie 2 4 2) (.tie 2 5 2)) (.pack [(0,7,8),(1,6,8)])))))) (.alt (.pack [(1,3,5),(2,7,8),(2,6,8)]) (.cut 3 (.alt (.tie 3 5 2) (.alt (.tie 3 5 3) (.cut 1 (.alt (.tie 1 3 2) (.tie 1 5 2)) (.pack [(0,7,8),(2,6,8)])))) (.pack [(2,4,5),(1,7,8),(1,6,8)]))))) (.alt (.pack [(2,4,6),(1,3,6),(2,4,7),(1,3,7)]) (.cut 8 (.cut 6 (.cut 2 (.alt (.tie 2 6 2) (.cut 1 (.tie 1 6 2) (.pack [(2,6,8)]))) (.pack [(1,6,8)])) (.pack [(2,4,8)])) (.pack [(2,4,6)]))))
theorem a0971 : certify 1706319 t0971 = true := by decide +kernel
#print axioms a0971
end Formal384b.Q13NineWord
