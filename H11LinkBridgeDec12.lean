module

public import H11FiveCliqueDec12
public import H11LinkSparseDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {F : Physical G}

namespace Link

abbrev forward (i j : Fin 6) := (i.val+1)%6 = j.val

theorem forwardStep : ∀ i j : Fin 6, forward i j →
    (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=4) ∨
    (i=4 ∧ j=5) ∨ (i=5 ∧ j=0) := by decide +kernel

theorem bitOne (G : Graph n) (x y : Fin n) (one : bit G x y = 1) : G.adj x y = true := by
  by_contra no
  rw [bitOff _ _ _ no] at one
  omega

def around (a b c d e f : Fin n) (i : Fin 6) : Fin n :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

theorem aroundImage (a b c d e f : Fin n) :
    Finset.univ.image (around a b c d e f) = {a,b,c,d,e,f} := by
  rw [show (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide]
  simp only [Finset.image_insert,Finset.image_singleton] <;> rfl

theorem aroundEdges (a b c d e f : Fin n) (full : score G a b c d e f = 6) :
    ∀ i j, cyclic6 i j → G.adj (around a b c d e f i) (around a b c d e f j) = true := by
  have h1 := bitLe G a b
  have h2 := bitLe G b c
  have h3 := bitLe G c d
  have h4 := bitLe G d e
  have h5 := bitLe G e f
  have h6 := bitLe G f a
  unfold score at full
  have along (i j : Fin 6) (h : forward i j) :
      G.adj (around a b c d e f i) (around a b c d e f j) = true := by
    rcases forwardStep i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bitOne G a b (by omega)
    · exact bitOne G b c (by omega)
    · exact bitOne G c d (by omega)
    · exact bitOne G d e (by omega)
    · exact bitOne G e f (by omega)
    · exact bitOne G f a (by omega)
  intro i j hij
  exact hij.elim (along i j) (fun e => (G.symm _ _).trans (along j i e))

theorem ofHex (A : Frame F) (z : Fin n) (zu : z ∈ F.U) (hex : Hex G (nbr G F.U z)) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  obtain ⟨a,b,c,d,e,f,sub,six,full⟩ := hex
  have inside (i : Fin 6) : around a b c d e f i ∈ nbr G F.U z := by
    apply sub
    rw [← aroundImage]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have inj : Function.Injective (around a b c d e f) := by
    have eq : (Finset.univ.image (around a b c d e f)).card =
        (Finset.univ : Finset (Fin 6)).card := by
      rw [aroundImage,six,Finset.card_univ,Fintype.card_fin]
    intro i j h
    exact Finset.card_image_iff.mp eq (Finset.mem_univ i) (Finset.mem_univ j) h
  exact originalOfSixRing A z zu ⟨around a b c d e f,inj,
    fun i => (Finset.mem_filter.mp (inside i)).1,
    fun i => (Finset.mem_filter.mp (inside i)).2,aroundEdges a b c d e f full⟩

theorem sparseLink (A : Frame F)
    (no : ¬ ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7)
    (z : Fin n) (zu : z ∈ F.U) : Sparse G (nbr G F.U z) :=
  ⟨fun h => no (ofHex A z zu h),fun C sub four h => no (originalOfFourInLink A z zu C sub four h)⟩

#print axioms ofHex
#print axioms sparseLink
end Link
end Formal384b.H11SinglePendant
