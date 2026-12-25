module

public import Q13NineWideWordDec12

@[expose] public section

namespace Formal384b.Q13NineWord
open Q13SixWord (Rel ge stripe join)
set_option maxRecDepth 16000

/-- Site 8 is of maximum degree; after removing it, site 7 is again
    of maximum degree. Ties are allowed in both choices. -/
def Ordered (J : Rel) (p : Nat) : Prop :=
  ∀ m ∈ [7,8], ∀ i < m, dg J p i (List.range (m+1)) ≤ dg J p m (List.range (m+1))

def raised (J : Rel) (m k : Nat) :=
  atMost ((List.range (m+1)).map (J m)) k &&&
  join ((List.range m).map fun i => ge ((List.range (m+1)).map (J i)) (k+1))

def unordered (J : Rel) :=
  join ([7,8].map fun m => join ((List.range 8).map (raised J m)))

def certify (g : Nat) (t : Ticket) : Bool :=
  (stripe 15 &&& (unordered (adj g) ||| assess (adj g) [] [] [] [] t)) == stripe 15

end Formal384b.Q13NineWord
