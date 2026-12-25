module

public import Q13NineTablesDec12
public import Q13AllSevenReceiptDec12
public import Q13NineFreeWideDec12

@[expose] public section

namespace Formal384b.Q13AllSeven
open Q13Nine (I)
open K7AtlasCover (rawEdge)

theorem fixed_tail (J : Graph 9) (b : I ≃ I) :
    ∃ g ∈ cat7, ∃ a : I ≃ I, (∀ i : I, 7 ≤ i.val → a i = b i) ∧
      ∀ i j : I, i.val < 7 → j.val < 7 → J.adj (a i) (a j) = rawEdge 7 g i.val j.val :=
  fixed_tail_of low_facts J b

theorem relabel (J : Graph 9) :
    ∃ g ∈ cat7, ∃ a : I ≃ I, ∀ i j : I, i.val < j.val → j.val < 7 →
      J.adj (a i) (a j) = rawEdge 7 g i.val j.val :=
  relabel_of low_facts J

#print axioms fixed_tail
#print axioms relabel
end Formal384b.Q13AllSeven

namespace Formal384b.Q13NineMap
open Q13Nine (I NineWideLaw NineLaw)
open Q13NineWord (adj Ordered)
open Q13AllSeven (cat7 low_facts)

theorem ordered (J : Graph 9) :
    ∃ g ∈ cat7, ∃ a : I ≃ I, ∃ p < 2^15, Tracks J a (adj g) p ∧ Ordered (adj g) p :=
  ordered_chart low_facts J

theorem wide_of_tickets (data : Tickets) : NineWideLaw := wide_of_tables low_facts data

theorem nine_of_tickets (data : Tickets) : NineLaw := nine_of_tables low_facts data

theorem original_of_tickets (data : Tickets) (G : Graph 13) (z v : Fin 13)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1) (deg : G.degree v = 2) :
    ∃ S, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ 6 :=
  original_of_tables low_facts data G z v q leaf deg

#print axioms ordered
#print axioms wide_of_tickets
#print axioms original_of_tickets
end Formal384b.Q13NineMap
