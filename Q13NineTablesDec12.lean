module

public import Q13NineWordGeometryDec12
public import Q13NineOrderDec12
public import Q13NineWordOrderSoundDec12

@[expose] public section

namespace Formal384b.Q13NineMap
open Q13AllSeven (LowFacts cat7)
open Q13NineWord (Ticket certify ordered_checked)
open Q13Nine (NineWideLaw NineLaw original_of_nine)
set_option maxHeartbeats 230000

def Tickets : Prop := ∀ g ∈ cat7, ∃ t : Ticket, certify g t = true

theorem wide_of_tables (low : LowFacts) (data : Tickets) : NineWideLaw := by
  intro J U A input
  obtain ⟨g,hg,a,p,hp,tr,order⟩ := ordered_chart low J
  obtain ⟨t,pass⟩ := data g hg
  exact of_granted tr U A (ordered_checked hp (to_budget tr U A input) order pass)

theorem nine_of_tables (low : LowFacts) (data : Tickets) : NineLaw :=
  (wide_of_tables low data).toNineLaw

theorem original_of_tables (low : LowFacts) (data : Tickets) (G : Graph 13) (z v : Fin 13)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1) (deg : G.degree v = 2) :
    ∃ S, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ 6 :=
  original_of_nine (nine_of_tables low data) G z v q leaf deg

#print axioms wide_of_tables
#print axioms nine_of_tables
#print axioms original_of_tables
end Formal384b.Q13NineMap
