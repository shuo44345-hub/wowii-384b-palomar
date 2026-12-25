module

public import HAnchorDoubleOrdinary

@[expose] public section

namespace Formal384b.Anchored.DoubleA
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a u b c d v e f : Fin n}
namespace Frame
variable (D : Frame m G t p q a u b c A B)

variable (K : Frame m G t p q d v e f A B)
include D K

theorem reject (ne : a ≠ d) : False := by
  let F : Nodes n := ({p,q} ∪ D.Special) ∪ K.Special
  let J := (D.High ∪ K.High) ∪ D.X
  let U := F ∪ J
  have few : U.card ≤ 5 := by
    have bound := (D.bothLimit K ne).2
    have roots := Finset.card_union_le ({p,q} : Nodes n) D.Special
    rw [show ({p,q} : Nodes n).card = 2 by simp [D.ne]] at roots
    have ff := Finset.card_union_le (({p,q} : Nodes n) ∪ D.Special) K.Special
    have hh := Finset.card_union_le D.High K.High
    have jj := Finset.card_union_le (D.High ∪ K.High) D.X
    have le := Finset.card_union_le F J
    unfold U F J
    unfold F J at le
    omega
  have width := D.width
  have cap := D.toSolo.cap (actualHigh G \ U) (2*m-5) Finset.sdiff_subset (by
    intro x hx
    obtain ⟨hi,out⟩ := Finset.mem_sdiff.mp hx
    rw [← D.cut.cover] at hi
    rcases Finset.mem_union.mp hi with l|r
    · have low := D.allA K ne x l (fun h => out (Finset.mem_union_left _ h))
      omega
    have low := D.allB K ne x r (fun h => out (Finset.mem_union_right _ h))
    omega)
  have rest := Finset.card_sdiff_add_card_inter (actualHigh G) U
  have ex : (actualHigh G ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  rw [actualHighCard,D.h] at rest
  omega

#print axioms reject

end Frame
end Formal384b.Anchored.DoubleA

namespace Formal384b.Anchored
open H11Strict H11SinglePendant
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}

theorem Solo.doubleA (S : Solo m G t p q A B)
    (two : (flimsy G A B {p,q}).card = 2) : False := by
  obtain ⟨a,d,ne,roster⟩ := Finset.card_eq_two.mp two
  obtain ⟨u,b,c,D⟩ := DoubleA.construct S two a (by rw [roster]; simp)
  obtain ⟨v,e,f,K⟩ := DoubleA.construct S two d (by rw [roster]; simp)
  exact D.reject K ne

#print axioms Solo.doubleA
end Formal384b.Anchored
