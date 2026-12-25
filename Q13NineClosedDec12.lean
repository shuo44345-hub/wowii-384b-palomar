module

public import Q13NineOrderedDec12
public import Q13NineTicketsClosedDec12
public import H11NineOriginalDec12

@[expose] public section

/-! The uncolored nine-site law, its original graph theorem in the
degree-one and degree-two case, and the arbitrary-order transfer to at
most eleven high vertices. All finite premises are discharged here. -/
namespace Formal384b.Q13NineClosed
open Q13Nine (NineWideLaw NineLaw)
open Q13NineMap (Tickets wide_of_tickets original_of_tickets)
set_option maxRecDepth 24000
set_option maxHeartbeats 450000

theorem data : Tickets := Q13NineWord.allTickets
theorem wide : NineWideLaw := wide_of_tickets data
theorem nine : NineLaw := wide.toNineLaw

theorem leaf_ear (G : Graph 13) (z v : Fin 13)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1) (deg : G.degree v = 2) :
    ∃ S, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ 6 :=
  original_of_tickets data G z v q leaf deg

theorem high_eleven {n : Nat} (G : Graph n)
    (q : 13 ≤ triangleValueCount G) (h : G.highCount ≤ 11) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n-7) ∧
      gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 :=
  H11Carry.original wide G q h

#print axioms data
#print axioms wide
#print axioms nine
#print axioms leaf_ear
#print axioms high_eleven
end Formal384b.Q13NineClosed
