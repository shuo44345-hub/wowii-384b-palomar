module

public import HAnyMatchingCoreDec12

@[expose] public section

/-! A maximum cut of actual high vertices, with designated high roots
on prescribed sides. Each root must retain at least one crossing edge. -/
namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11Strict
variable {n : Nat} {G : Graph n} {P Q A B L M : Nodes n}

structure Pads (G : Graph n) (P L : Nodes n) : Prop where
  two : ∀ t ∈ L, G.degree t = 2
  pin : ∀ t ∈ L, ∀ x, G.adj t x = true → x ∈ P
  paid : ∀ x ∈ P, ∃ t ∈ L, G.adj t x = true

structure Rule (G : Graph n) (P Q A B : Nodes n) : Prop where
  apart : Disjoint A B
  cover : A ∪ B = actualHigh G
  left : P ⊆ A
  right : Q ⊆ B
  red : ∀ x ∈ P, ∃ y ∈ B, G.adj x y = true
  blue : ∀ y ∈ Q, ∃ x ∈ A, G.adj y x = true

structure Opt (G : Graph n) (P Q A B : Nodes n) : Prop extends Rule G P Q A B where
  least : ∀ X Y, Rule G P Q X Y → edgeCount G A + edgeCount G B ≤ edgeCount G X + edgeCount G Y

namespace Rule
variable (R : Rule G P Q A B)
include R

theorem swap : Rule G Q P B A :=
  ⟨R.apart.symm,(Finset.union_comm _ _).trans R.cover,R.right,R.left,R.blue,R.red⟩

theorem high : A ⊆ actualHigh G := by rw [←R.cover]; exact Finset.subset_union_left
theorem out {x : Fin n} (h : x ∈ A) : x ∉ B := fun k => Finset.disjoint_left.mp R.apart h k

theorem other : actualHigh G \ A = B := by
  rw [← R.cover,Finset.union_sdiff_cancel_left R.apart]

theorem optimize : ∃ X Y, Opt G P Q X Y := by
  classical
  let F := (actualHigh G).powerset.filter (fun X => Rule G P Q X (actualHigh G \ X))
  have ok {X Y : Nodes n} (r : Rule G P Q X Y) : X ∈ F := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr r.high,by rw [r.other]; exact r⟩
  obtain ⟨X,hx,best⟩ := Finset.exists_min_image F
    (fun X => edgeCount G X + edgeCount G (actualHigh G \ X)) ⟨A,ok R⟩
  refine ⟨X,actualHigh G \ X,(Finset.mem_filter.mp hx).2,?_⟩
  intro J K r
  have le := best J (ok r)
  rwa [r.other] at le

end Rule

/-- A movable vertex is neither pinned nor the unique remaining
crossing contact of an oppositely pinned vertex. -/
def Movable (G : Graph n) (P Q A : Nodes n) (x : Fin n) : Prop :=
  x ∉ P ∧ ∀ y ∈ Q, ∃ z ∈ A, z ≠ x ∧ G.adj y z = true

namespace Opt
variable (F : Opt G P Q A B)
include F

theorem swap : Opt G Q P B A := by
  refine ⟨F.toRule.swap,?_⟩
  intro X Y r
  have le := F.least _ _ r.swap
  omega

theorem move (x : Fin n) (xa : x ∈ A) (free : Movable G P Q A x) :
    Rule G P Q (A.erase x) (insert x B) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨ne,ya⟩ := Finset.mem_erase.mp hy
    exact (Finset.mem_insert.mp h).elim ne (F.toRule.out ya)
  · rw [← F.cover]
    ext y
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_insert]
    by_cases e : y = x
    · subst y; simp [xa]
    · simp [e]
  · intro y yp
    exact Finset.mem_erase.mpr ⟨fun eq => free.1 (eq ▸ yp),F.left yp⟩
  · intro y yq
    exact Finset.mem_insert.mpr (Or.inr (F.right yq))
  · intro y yp
    obtain ⟨z,zb,e⟩ := F.red y yp
    exact ⟨z,Finset.mem_insert.mpr (Or.inr zb),e⟩
  · intro y yq
    obtain ⟨z,za,ne,e⟩ := free.2 y yq
    exact ⟨z,Finset.mem_erase.mpr ⟨ne,za⟩,e⟩

theorem balance (x : Fin n) (xa : x ∈ A) (free : Movable G P Q A x) :
    degreeOn G A x ≤ degreeOn G B x := by
  have cmp := F.least _ _ (F.move x xa free)
  rw [edgeErase G xa,edgeInsert G B x (F.toRule.out xa)] at cmp
  omega

theorem tied (x : Fin n) (xa : x ∈ A) (free : Movable G P Q A x)
    (equal : degreeOn G A x = degreeOn G B x) : Opt G P Q (A.erase x) (insert x B) := by
  refine ⟨F.move x xa free,?_⟩
  intro X Y r
  have cmp := F.least X Y r
  rw [edgeErase G xa] at cmp
  rw [edgeInsert G B x (F.toRule.out xa)]
  omega

end Opt
#print axioms Rule.optimize
#print axioms Opt.balance
#print axioms Opt.tied
end Formal384b.Anchored
