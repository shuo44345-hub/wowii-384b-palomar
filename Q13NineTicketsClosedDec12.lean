module

public import Q13AllSevenDefsDec12
public import Q13NineSegment00Dec12
public import Q13NineSegment01Dec12
public import Q13NineSegment02Dec12
public import Q13NineSegment03Dec12
public import Q13NineSegment04Dec12
public import Q13NineSegment05Dec12
public import Q13NineSegment06Dec12
public import Q13NineSegment07Dec12
public import Q13NineSegment08Dec12
public import Q13NineSegment09Dec12
public import Q13NineSegment10Dec12
public import Q13NineSegment11Dec12

@[expose] public section

namespace Formal384b.Q13NineWord
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem allTickets : ∀ g ∈ Formal384b.Q13AllSeven.cat7, ∃ t : Ticket, certify g t = true := by
  change Issued Formal384b.Q13AllSeven.cat7
  have certified := chain (chain (chain (segment00) (chain (segment01) (segment02))) (chain (segment03) (chain (segment04) (segment05)))) (chain (chain (segment06) (chain (segment07) (segment08))) (chain (segment09) (chain (segment10) (segment11))))
  exact certified
#print axioms allTickets
end Formal384b.Q13NineWord
