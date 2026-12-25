module

public import HAnchorCountsDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q : Fin n}
namespace Solo
variable (S : Solo m G t p q A B)
include S

/-- The two roots cannot both prefer the nonroots on their own
side (even allowing ties). Otherwise flip all nonroots at once. -/
theorem jointFlip (red : ∀ x ∈ ({p,q} : Nodes n), ∃ y ∈ A \ {p,q}, G.adj x y = true) :
    degreeOn G (A \ {p,q}) p + degreeOn G (A \ {p,q}) q <
      degreeOn G B p + degreeOn G B q := by
  let R := A \ {p,q}
  have po : p ∉ R := by simp [R]
  have qo : q ∉ R := by simp [R]
  have pb := S.cut.toRule.out S.pa
  have qb := S.cut.toRule.out S.qa
  have asplit : insert p (insert q R) = A := by
    ext x
    simp only [R,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
    by_cases xp : x = p
    · subst x; simp [S.pa]
    by_cases xq : x = q
    · subst x; simp [S.qa]
    simp [xp,xq]
  have pin : Rule G {p,q} ∅ (insert p (insert q B)) R := by
    refine ⟨?_,?_,?_,Finset.empty_subset _,red,by simp⟩
    · apply Finset.disjoint_left.mpr
      intro x h xr
      rcases Finset.mem_insert.mp h with e | h
      · subst x; exact po xr
      rcases Finset.mem_insert.mp h with e | h
      · subst x; exact qo xr
      exact S.cut.toRule.out (Finset.mem_sdiff.mp xr).1 h
    · rw [← S.cut.cover]
      calc
        _ = insert p (insert q R) ∪ B := by
          ext x
          simp only [Finset.mem_union,Finset.mem_insert]
          tauto
        _ = _ := by rw [asplit]
    · exact Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
  by_contra no
  have cmp : edgeCount G (insert p (insert q B)) + edgeCount G R ≤
      edgeCount G A + edgeCount G B := by
    rw [← asplit,edgeInsert G _ _ (show p ∉ insert q B by simp [S.ne,pb]),
      edgeInsert G _ _ qb,degreeAdd G _ _ _ qb,
      edgeInsert G _ _ (show p ∉ insert q R by simp [S.ne,po]),
      edgeInsert G _ _ qo,degreeAdd G _ _ _ qo]
    change ¬ degreeOn G R p + degreeOn G R q < _ at no
    omega
  have best : Opt G {p,q} ∅ (insert p (insert q B)) R :=
    ⟨pin,fun X Y h => cmp.trans (S.cut.least X Y h)⟩
  have S' : Solo m G t p q (insert p (insert q B)) R :=
    ⟨S.C,S.fail,S.two,S.only,S.pair,S.ne,S.width,S.h,best⟩
  have size := S'.aSize
  rw [Finset.card_insert_of_notMem (show p ∉ insert q B by simp [S.ne,pb]),
    Finset.card_insert_of_notMem qb,S.bSize] at size
  omega

theorem lightOnly (x : Fin n) (xl : x ∈ S.L) (z : Fin n) (zb : z ∈ B)
    (xz : G.adj x z = true) : nbr G B x = {z} := by
  have one : (nbr G B x).card = 1 := (Finset.mem_filter.mp xl).2
  exact (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨zb,xz⟩))
      (show (nbr G B x).card ≤ ({z} : Nodes n).card by rw [one,Finset.card_singleton])).symm

theorem stalled (two : S.L.card = 2) :
    ∃ x ∈ S.L, ∀ y ∈ A \ {p,q}, G.adj x y ≠ true := by
  have eq : S.L = {p,q} :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [two,S.ne])
  by_contra failure
  have get (x : Fin n) (xp : x ∈ ({p,q} : Nodes n)) :
      ∃ y ∈ A \ {p,q}, G.adj x y = true := by
    by_contra none
    exact failure ⟨x,by rw [eq]; exact xp,fun y hy e => none ⟨y,hy,e⟩⟩
  have one (x : Fin n) (xp : x ∈ ({p,q} : Nodes n)) : degreeOn G B x = 1 :=
    (Finset.mem_filter.mp (show x ∈ S.L by rw [eq]; exact xp)).2
  have pos (x : Fin n) (xp : x ∈ ({p,q} : Nodes n)) : 1 ≤ degreeOn G (A \ {p,q}) x := by
    obtain ⟨y,hy,xy⟩ := get x xp
    exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,xy⟩⟩
  have cmp := S.jointFlip get
  rw [one p (by simp),one q (by simp)] at cmp
  have pp := pos p (by simp)
  have qq := pos q (by simp)
  omega

end Solo
#print axioms Solo.jointFlip
#print axioms Solo.stalled
end Formal384b.Anchored
