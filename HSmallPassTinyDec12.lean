module

public import HSmallCheckDec12

@[expose] public section
namespace Formal384b.OddTest
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

def rows1x00 : List (Nat × Tree) := [
  (0,.cut 0 .z .z (.use 0 0 []))]

theorem ok1x00 : Certified 1 (rows1x00.map Prod.fst) := by
  apply bundle
  decide +kernel

#print axioms ok1x00

def rows3x00 : List (Nat × Tree) := [
  (0,.cut 0 .z .z (.use 0 0 [])),
  (1,.cut 0 .z .z (.use 0 1 [])),
  (3,.cut 0 .z .z (.cut 1 .z .z .z)),
  (7,.cut 0 .z (.cut 1 .z .z (.cut 2 .z .z .z)) (.cut 1 .z (.cut 2 .z .z .z) .z))]

theorem ok3x00 : Certified 3 (rows3x00.map Prod.fst) := by
  apply bundle
  decide +kernel

#print axioms ok3x00

def rows5x00 : List (Nat × Tree) := [
  (0,.cut 0 .z .z (.use 0 0 [])),
  (1,.cut 0 .z .z (.use 0 1 [])),
  (3,.cut 0 .z .z (.cut 1 .z .z .z)),
  (7,.cut 0 .z .z (.cut 1 .z .z .z)),
  (15,.cut 0 .z .z (.cut 1 .z .z .z)),
  (19,.cut 3 .z .z (.use 3 3 [])),
  (20,.cut 0 .z .z (.use 0 3 [])),
  (21,.cut 0 .z .z (.cut 1 .z .z .z)),
  (23,.cut 3 .z .z (.use 3 0 [])),
  (28,.cut 0 .z .z (.cut 1 .z .z .z)),
  (29,.cut 0 .z .z (.cut 1 .z .z .z)),
  (31,.cut 3 .z .z (.use 3 0 [])),
  (54,.cut 0 .z .z (.cut 1 .z .z .z)),
  (55,.cut 4 .z .z (.use 4 4 [])),
  (58,.cut 0 .z .z (.cut 1 .z .z .z)),
  (59,.cut 3 .z .z (.use 3 1 [])),
  (62,.cut 0 .z .z (.cut 1 .z .z .z)),
  (63,.cut 4 .z .z (.use 4 0 [])),
  (126,.cut 0 .z .z (.cut 1 .z .z .z)),
  (127,.cut 2 .z (.cut 3 .z .z (.cut 4 .z .z .z)) (.cut 3 .z (.cut 4 .z .z .z) .z)),
  (183,.cut 4 .z .z (.use 4 4 [])),
  (184,.cut 0 .z .z (.use 0 4 [])),
  (185,.cut 0 .z .z (.cut 4 .z .z .z)),
  (187,.cut 4 .z .z (.use 4 0 [])),
  (191,.cut 4 .z .z (.use 4 0 [])),
  (207,.cut 1 .z (.cut 2 .z .z (.cut 3 .z .z .z)) (.cut 2 .z (.cut 3 .z .z .z) .z)),
  (220,.cut 0 .z .z (.cut 1 .z .z .z)),
  (221,.cut 2 .z .z (.cut 3 .z .z .z)),
  (223,.cut 3 .z (.cut 4 .z .z (.cut 1 .z .z .z)) (.cut 4 .z (.cut 1 .z .z .z) .z)),
  (254,.cut 4 .z .z (.cut 0 .z .z .z)),
  (255,.cut 4 .z (.cut 2 (.cut 3 .z (.use 3 3 [[0,3],[1,3]]) (.use 3 3 [[0,3],[1,3]])) (.cut 3 (.use 2 2 [[0,2],[1,2]]) .z (.use 3 2 [[0,3],[1,3]])) (.use 2 3 [[0,2],[1,2]])) (.cut 2 .z (.use 2 2 [[0,2],[1,2],[2,3]]) .z)),
  (495,.cut 1 (.cut 2 .z (.cut 3 .z .z (.cut 4 .z .z .z)) (.cut 3 .z (.cut 4 .z .z .z) .z)) (.cut 2 (.cut 3 .z .z (.cut 4 .z .z .z)) .z (.cut 3 (.use 2 4 [[0,2]]) .z .z)) (.cut 2 (.cut 3 .z (.cut 4 .z .z .z) .z) (.cut 3 (.use 1 4 [[0,1]]) .z .z) .z)),
  (511,.cut 0 (.cut 1 .z (.cut 2 .z .z (.cut 3 (.use 2 4 [[1,2]]) (.use 2 3 [[1,2],[2,4]]) .z)) (.cut 2 .z (.cut 3 (.use 1 4 [[1,2]]) (.use 1 3 [[1,2],[1,4]]) .z) .z)) (.cut 1 (.cut 2 .z .z (.cut 3 (.use 2 4 [[0,2]]) (.use 2 3 [[0,2],[2,4]]) .z)) .z (.cut 2 (.cut 3 (.use 1 4 [[0,1]]) (.use 1 3 [[0,1],[1,4]]) .z) .z .z)) (.cut 1 (.cut 2 .z (.cut 3 (.use 0 4 [[0,2]]) (.use 0 3 [[0,2],[0,4]]) .z) .z) (.cut 2 (.cut 3 (.use 0 4 [[0,1]]) (.use 0 3 [[0,1],[0,4]]) .z) .z .z) .z)),
  (1023,.cut 0 (.cut 1 .z (.use 1 1 [[0,1],[1,2],[1,3],[1,4]]) (.use 1 1 [[1,2],[1,3],[1,4]])) (.use 0 0 [[0,1],[0,2],[0,3],[0,4]]) (.use 0 0 [[0,1],[0,2],[0,3],[0,4]]))]

theorem ok5x00 : Certified 5 (rows5x00.map Prod.fst) := by
  apply bundle
  decide +kernel

#print axioms ok5x00
end Formal384b.OddTest
