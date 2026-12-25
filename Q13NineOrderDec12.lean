module

public import Mathlib.Data.Finset.Max
public import Q13NineValuesDec12
public import Q13AllSevenLabelDec12

@[expose] public section

/-! Remove a maximum-degree vertex and then a maximum-degree vertex of
the remainder. Prefix normalization preserves this choice of last two
vertices, even in the presence of ties. -/
namespace Formal384b.Q13NineMap
open Q13Nine (I)
open Q13NineWord (span adj dg)
open Q13SixWord (Rel)
open Q13AllSeven (cat7 LowFacts fixed_tail_of)
open H11Rank (degreeOn)
set_option maxHeartbeats 280000

def Order (M : Rel) (p : Nat) : Prop :=
  ∀ m ∈ [7,8], ∀ i < m, dg M p i (List.range (m+1)) ≤ dg M p m (List.range (m+1))

def drop (x : I) : Finset I := Finset.univ.erase x

theorem other (x : I) : (drop x).Nonempty := by
  by_cases h : x = 0
  · subst x
    exact ⟨1,Finset.mem_erase.mpr ⟨by decide,Finset.mem_univ _⟩⟩
  exact ⟨0,Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩⟩

theorem tail_perm (x y : I) (yx : y ≠ x) : ∃ b : I ≃ I, b 8 = x ∧ b 7 = y := by
  let u := Equiv.swap (8 : I) x
  have ux : u 8 = x := Equiv.swap_apply_left _ _
  have ux7 : x ≠ u 7 := fun h => (by decide : (8:I) ≠ 7) (u.injective (ux.trans h))
  refine ⟨u.trans (Equiv.swap (u 7) y),?_,?_⟩
  · rw [Equiv.trans_apply,ux,Equiv.swap_apply_of_ne_of_ne ux7 (Ne.symm yx)]
  · exact Equiv.swap_apply_left _ _

theorem mem_drop (a : I ≃ I) {j : Nat} (hj : j < 8) :
    pt a j ∈ drop (pt a 8) := by
  have diff : pt a j ≠ pt a 8 := fun e => (by omega : j ≠ 8) (pt_inj a (by omega) (by decide) e)
  exact Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩

theorem cut_exact {J : Graph 9} {a : I ≃ I} {M : Rel} {p : Nat}
    (tracks : Tracks J a M p) (i : Nat) (hi : i < 9) :
    dg M p i (List.range 8) = degreeOn J (drop (pt a 8)) (pt a i) := by
  apply degree_exact tracks i hi _ _ List.nodup_range
  · intro j hj
    have := List.mem_range.mp hj
    omega
  intro x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := back a x
    have ne : j ≠ 8 := by
      intro eq
      subst j
      exact (Finset.mem_erase.mp hx).1 rfl
    exact ⟨j,List.mem_range.mpr (by omega),rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact mem_drop a (List.mem_range.mp hj)

theorem ordered_chart (facts : LowFacts) (J : Graph 9) :
    ∃ g ∈ cat7, ∃ a : I ≃ I, ∃ p < 2^15, Tracks J a (adj g) p ∧ Order (adj g) p := by
  obtain ⟨x,_,largest⟩ := Finset.exists_max_image (Finset.univ : Finset I) J.degree
    ⟨0,Finset.mem_univ _⟩
  obtain ⟨y,hy,second⟩ := Finset.exists_max_image (drop x) (degreeOn J (drop x)) (other x)
  obtain ⟨b,bx,by'⟩ := tail_perm x y (Finset.mem_erase.mp hy).1
  obtain ⟨g,hg,a,tail,pre⟩ := fixed_tail_of facts J b
  obtain ⟨p,hp,tr⟩ := encode J a g (fun i j ij hj => pre i j (Nat.lt_trans ij hj) hj)
  have ax : pt a 8 = x := (small a 8 (by decide)).trans ((tail 8 (by decide)).trans bx)
  have ay : pt a 7 = y := (small a 7 (by decide)).trans ((tail 7 (by decide)).trans by')
  refine ⟨g,hg,a,p,hp,tr,?_⟩
  intro m hm i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · change dg (adj g) p i (List.range 8) ≤ dg (adj g) p 7 (List.range 8)
    have remain := mem_drop a (j := i) (by omega)
    rw [ax] at remain
    rw [cut_exact tr i (by omega),cut_exact tr 7 (by decide),ax,ay]
    exact second _ remain
  · change dg (adj g) p i span ≤ dg (adj g) p 8 span
    rw [total_exact tr i (by omega),total_exact tr 8 (by decide),ax]
    exact largest _ (Finset.mem_univ _)

#print axioms tail_perm
#print axioms cut_exact
#print axioms ordered_chart
end Formal384b.Q13NineMap
