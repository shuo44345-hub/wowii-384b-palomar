module

public import Q13NineLedgerDec12
public import Q13NineTicket0000Dec12
public import Q13NineTicket0001Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem batch0000 : Issued [192312] :=
  attach a0000 (empty)
theorem batch0001 : Issued [259888,417464,448116,450097,454448] :=
  attach a0001 (attach a0002 (attach a0003 (attach a0004 (attach a0005 (empty)))))
theorem segment00 : Issued [192312,259888,417464,448116,450097,454448] :=
  chain (batch0000) (batch0001)
#print axioms segment00
end Formal384b.Q13NineWord
