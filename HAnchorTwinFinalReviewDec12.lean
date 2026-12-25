module

public import HAnchorTwinPackReviewDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

theorem reject : False := by
  have width := S.width
  have mini := F.minM
  have pos : 1 ≤ F.M := by omega
  have target : F.M = 2*m - 4 - S.X.card - F.delta := rfl
  have zc := F.zSize
  by_cases alert : ∃ w, F.Alert w
  · obtain ⟨w,hit⟩ := alert
    obtain ⟨Y,ya,size,pay⟩ := F.alertPack hit
    apply S.pack Y (F.Z.erase w) ya ((Finset.erase_subset _ _).trans F.zSub) F.M _ pay _ pos
    · have sub : F.Z ⊆ insert w (F.Z.erase w) := by
        intro z h
        by_cases e : z = w
        · exact Finset.mem_insert.mpr (.inl e)
        exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨e,h⟩))
      have le := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
      omega
    · intro z hz
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hz
      by_contra low
      have high := Nat.lt_of_not_ge low
      have ok : ¬ F.Alert z := fun other => ne (F.onlyAlert hit other)
      exact (F.expensive (F.hW h high) ok high).2.2.1 ⟨w,hit⟩
  have quiet : ¬ ∃ z, F.right.Intruder z := by
    rintro ⟨z,h⟩
    exact alert ⟨z,F.activeAlert h⟩
  obtain ⟨Y,ya,size,pay⟩ := F.ordinaryPack quiet
  have count : F.M ≤ Y.card + F.Z.card := by omega
  by_cases low : ∀ z ∈ F.Z, G.trianglesAt z ≤ F.M
  · exact S.pack Y F.Z ya F.zSub F.M count pay low pos
  simp only [not_forall,not_le] at low
  obtain ⟨w,wz,hi⟩ := low
  obtain ⟨x0,lowV,_,rest⟩ := F.expensive (F.hW wz hi) (fun h => alert ⟨w,h⟩) hi
  apply S.pack Y (insert v (F.Z.erase w)) ya (Finset.insert_subset F.right.gb
    ((Finset.erase_subset _ _).trans F.zSub)) F.M _ pay _ pos
  · rw [Finset.card_insert_of_notMem (fun h => F.notInZ x0 (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem wz]
    have nz := Finset.card_pos.mpr ⟨w,wz⟩
    omega
  · intro z hz
    rcases Finset.mem_insert.mp hz with e|h
    · subst z; exact lowV
    obtain ⟨ne,old⟩ := Finset.mem_erase.mp h
    by_contra fail
    exact fail (rest z (F.hW old (Nat.lt_of_not_ge fail)) ne)

end BlueDuo

theorem Solo.doubleB (S : Solo m G t p q A B)
    (two : (flimsy G B A (anchors G {p,q} B)).card = 2) : False := by
  obtain ⟨a,c,u,v,F⟩ := S.blueDuo two
  exact F.reject

#print axioms Solo.doubleB
end Formal384b.Anchored
