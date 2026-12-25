module

public import HAnyEarTransferDec12
public import Q13NineClosedDec12

@[expose] public section

/-! A direct statement on the original graph; no hypotheses about
degrees, root positions, auxiliary graphs, or witness catalogues. -/
namespace Formal384b.Q13Complete
open EarTransfer (twelve thirteen_of_wide fourteen)
open H11Reserve (Avoids restrictOmit)
variable {n : Nat}

/-- The q = 13 specialization in exactly the form of Conjecture384b. -/
theorem thirteen (G : Graph n) (con : Connected G) (q : triangleValueCount G = 13) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 :=
  thirteen_of_wide Q13NineClosed.wide G con q

theorem exact_seven (G : Graph n) (con : Connected G) (q : triangleValueCount G = 13) :
    (∃ S, Omittable G S ∧ cardinal S = 7) ∧
    (∃ D, TwoDominating G D ∧ cardinal D = n-7) ∧ gammaTwo G ≤ n-7 := by
  have bound := thirteen G con q
  obtain ⟨S,hs,many⟩ := (target_iff_omittable G).mp bound
  let W := ((List.finRange n).filter S).toFinset
  have card : W.card = cardinal S := List.toFinset_card_of_nodup
    (List.filter_sublist.nodup (List.nodup_finRange n))
  have avoid (v : Fin n) (h : v ∈ W) : Avoids G W v := by
    obtain ⟨a,b,ab,va,vb,ao,bo⟩ := hs v (by simpa [W] using h)
    exact ⟨a,b,ab,va,vb,by simp [W,ao],by simp [W,bo]⟩
  obtain ⟨T,ok,size,gm⟩ := restrictOmit G W 7 (by omega) avoid
  have co := cardinal_complement T
  exact ⟨⟨T,ok,size⟩,⟨complement T,(omittable_complement_iff G T).mp ok,by omega⟩,gm⟩

theorem interval (G : Graph n) (con : Connected G)
    (lo : 12 ≤ triangleValueCount G) (hi : triangleValueCount G ≤ 14) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  rcases (show triangleValueCount G = 12 ∨ triangleValueCount G = 13 ∨
      triangleValueCount G = 14 by omega) with q|q|q
  · exact twelve G con q
  · exact thirteen G con q
  · exact fourteen G con q

#print axioms thirteen
#print axioms exact_seven
#print axioms interval
end Formal384b.Q13Complete
