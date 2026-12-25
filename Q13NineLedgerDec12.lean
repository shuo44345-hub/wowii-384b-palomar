module

public import Q13NineWordOrderDec12

@[expose] public section

namespace Formal384b.Q13NineWord
def Issued (L : List Nat) : Prop := ∀ g ∈ L, ∃ t : Ticket, certify g t = true

theorem empty : Issued [] := by simp [Issued]

theorem attach {g : Nat} {t : Ticket} {L : List Nat}
    (head : certify g t = true) (tail : Issued L) : Issued (g::L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact ⟨t,head⟩
  · exact tail x h

theorem chain {L M : List Nat} (a : Issued L) (b : Issued M) : Issued (L ++ M) := by
  intro x h
  exact (List.mem_append.mp h).elim (a x) (b x)

#print axioms attach
#print axioms chain
end Formal384b.Q13NineWord
