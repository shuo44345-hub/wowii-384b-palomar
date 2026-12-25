module

public import Q13AllSevenSoundDec12
public import Q13NineProjectDec12

@[expose] public section

namespace Formal384b.Q13AllSeven
open K7AtlasCover (Rel maskRel rawEdge)
open Q13Nine (I)
set_option maxHeartbeats 220000

def emb (x : Fin 7) : I := ⟨x.val,by omega⟩
def onFirst (a : Fin 7 → Fin 7) (i : I) : I :=
  if h : i.val < 7 then emb (a ⟨i.val,h⟩) else i

theorem onFirst_emb (a : Fin 7 → Fin 7) (i : Fin 7) :
    onFirst a (emb i) = emb (a i) := by
  unfold onFirst
  rw [dif_pos (show (emb i).val < 7 from i.isLt)]
  rfl

theorem onFirst_inverse (a b : Fin 7 → Fin 7) (law : ∀ i, b (a i) = i)
    (i : I) : onFirst b (onFirst a i) = i := by
  by_cases h : i.val < 7
  · let j : Fin 7 := ⟨i.val,h⟩
    change onFirst b (onFirst a (emb j)) = emb j
    rw [onFirst_emb,onFirst_emb,law]
  · simp [onFirst,h]

/-- The final two labels can be prescribed independently before the
seven-site normalization. -/
theorem fixed_tail_of (facts : LowFacts) (J : Graph 9) (b : I ≃ I) :
    ∃ g ∈ cat7, ∃ a : I ≃ I, (∀ i : I, 7 ≤ i.val → a i = b i) ∧
      ∀ i j : I, i.val < 7 → j.val < 7 → J.adj (a i) (a j) = rawEdge 7 g i.val j.val := by
  let A : Rel (Fin 7) := fun i j => J.adj (b (emb i)) (b (emb j))
  obtain ⟨g,hg,⟨p⟩⟩ := seven_all_of facts A (fun _ _ => J.symm _ _) (fun _ => J.loopless _)
  let a : I ≃ I := ⟨onFirst p.inv,onFirst p.to,onFirst_inverse _ _ p.right,
    onFirst_inverse _ _ p.left⟩
  refine ⟨g,hg,a.trans b,?_,?_⟩
  · intro i hi
    change b (onFirst p.inv i) = b i
    rw [onFirst,dif_neg (Nat.not_lt_of_ge hi)]
  · intro i j hi hj
    let x : Fin 7 := ⟨i.val,hi⟩
    let y : Fin 7 := ⟨j.val,hj⟩
    change J.adj (b (onFirst p.inv (emb x))) (b (onFirst p.inv (emb y))) = maskRel 7 g x y
    rw [onFirst_emb,onFirst_emb]
    change A (p.inv x) (p.inv y) = _
    rw [p.adj,p.right,p.right]

theorem relabel_of (facts : LowFacts) (J : Graph 9) :
    ∃ g ∈ cat7, ∃ a : I ≃ I, ∀ i j : I, i.val < j.val → j.val < 7 →
      J.adj (a i) (a j) = rawEdge 7 g i.val j.val := by
  obtain ⟨g,hg,a,_,edge⟩ := fixed_tail_of facts J (Equiv.refl I)
  exact ⟨g,hg,a,fun i j ij hj => edge i j (Nat.lt_trans ij hj) hj⟩

#print axioms fixed_tail_of
#print axioms relabel_of
end Formal384b.Q13AllSeven
