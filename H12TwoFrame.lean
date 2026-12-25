module

public import H12TwoBase

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn)
variable {n : Nat}

def weight (G : Graph n) (s : Fin n) (U P R : Finset (Fin n)) (v : Fin n) :=
  (G.adj v s).toNat + degreeOn G U v + (if v ∈ P then 1 else 0) + (if v ∈ R then 1 else 0)

/-- The nine ordinary vertices, two port pairs, and the support-derived
    geometric facts. The weight is not a free rank or degree variable. -/
structure Frame (G : Graph n) where
  s : Fin n
  U : Finset (Fin n)
  P : Finset (Fin n)
  R : Finset (Fin n)
  nine : U.card = 9
  twoP : P.card = 2
  twoR : R.card = 2
  ps : P ⊆ U
  rs : R ⊆ U
  distinct : P ≠ R
  pGuard : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    1 ≤ (G.adj p s).toNat + (G.adj p q).toNat
  pOne : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → G.adj q s = true →
    (G.adj p s).toNat + (G.adj p q).toNat = 1
  rGuard : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → G.adj p s = true ∧ G.adj p q = true
  floor : ∀ v ∈ U, 4 ≤ weight G s U P R v
  scarce : (U.filter (fun v => weight G s U P R v = 4)).card ≤ 3

variable {G : Graph n}

def Frame.d (F : Frame G) : Fin n → Nat := weight G F.s F.U F.P F.R

def Good (F : Frame G) (B : Finset (Fin n)) : Prop :=
  B ⊆ F.U ∧ B.card = 4 ∧ (∃ p ∈ F.P, p ∈ B) ∧ (∃ r ∈ F.R, r ∈ B) ∧
    ∀ w ∈ F.U, w ∉ B → 2 ≤ (G.adj w F.s).toNat + degreeOn G B w

theorem Frame.budget (F : Frame G) (T : Finset (Fin n)) (sub : T ⊆ F.U) :
    (T.filter (fun v => F.d v = 4)).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) F.scarce
  intro v hv
  obtain ⟨h,d⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨sub h,d⟩

theorem plainRow (F : Frame G) (x : Fin n) (xu : x ∈ F.U)
    (xp : x ∉ F.P) (xr : x ∉ F.R)
    (Q : Finset (Finset (Fin n))) (sub : Q ⊆ F.U.powersetCard 4) :
    (Q.filter (fun B => x ∉ B ∧ (G.adj x F.s).toNat + degreeOn G B x < 2)).card ≤
      5 + (if F.d x = 4 then 12 else 0) := by
  let A := F.U.erase x
  have eight : A.card = 8 := by rw [Finset.card_erase_of_mem xu,F.nine]
  have eq : F.d x = (G.adj x F.s).toNat + degreeOn G A x := by
    simp [Frame.d,weight,xp,xr,A,degErase]
  have mn := F.floor x xu
  change 4 ≤ F.d x at mn
  rw [eq] at mn ⊢
  have upper : degreeOn G A x < 9 := by have k := degBound G x A; omega
  refine le_trans ?_ (sharedRow (G.adj x F.s) ⟨degreeOn G A x,upper⟩ mn)
  refine le_trans (Finset.card_le_card ?_) (fourBound G x A eight (G.adj x F.s))
  intro B hb
  obtain ⟨hq,off,low⟩ := Finset.mem_filter.mp hb
  obtain ⟨s,c⟩ := Finset.mem_powersetCard.mp (sub hq)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr ⟨s,off⟩,c⟩,low⟩

def sharedPool (U : Finset (Fin n)) (p q t : Fin n) :=
  U.powersetCard 4 \
    (((U.erase p).erase q).powersetCard 4 ∪ ((U.erase p).erase t).powersetCard 4)

theorem sharedMem (U : Finset (Fin n)) (p q t : Fin n) (B : Finset (Fin n)) :
    B ∈ sharedPool U p q t ↔
      B ⊆ U ∧ B.card = 4 ∧ (p ∈ B ∨ (q ∈ B ∧ t ∈ B)) := by
  simp only [sharedPool,Finset.mem_sdiff,Finset.mem_union,Finset.mem_powersetCard,
    Finset.subset_erase]
  grind only

theorem sharedCount (U : Finset (Fin n)) (nine : U.card = 9) (p q t : Fin n)
    (hp : p ∈ U) (hq : q ∈ U) (ht : t ∈ U) (pq : p ≠ q) (pt : p ≠ t) (qt : q ≠ t) :
    (sharedPool U p q t).card = 71 := by
  let A := (U.erase p).erase q
  let C := (U.erase p).erase t
  have hq' : q ∈ U.erase p := Finset.mem_erase.mpr ⟨Ne.symm pq,hq⟩
  have ht' : t ∈ U.erase p := Finset.mem_erase.mpr ⟨Ne.symm pt,ht⟩
  have ht'' : t ∈ A := Finset.mem_erase.mpr ⟨Ne.symm qt,ht'⟩
  have a : A.card = 7 := by rw [Finset.card_erase_of_mem hq',Finset.card_erase_of_mem hp,nine]
  have c : C.card = 7 := by rw [Finset.card_erase_of_mem ht',Finset.card_erase_of_mem hp,nine]
  have eq : A.powersetCard 4 ∩ C.powersetCard 4 = (A.erase t).powersetCard 4 := by
    ext B
    simp only [A,C,Finset.mem_inter,Finset.mem_powersetCard,Finset.subset_erase]
    grind only
  have sub : A.powersetCard 4 ∪ C.powersetCard 4 ⊆ U.powersetCard 4 := by
    intro B hb
    simp only [A,C,Finset.mem_union,Finset.mem_powersetCard,Finset.subset_erase] at hb ⊢
    grind only
  unfold sharedPool
  rw [Finset.card_sdiff_of_subset sub,Finset.card_union,eq,
    Finset.card_powersetCard,Finset.card_powersetCard,Finset.card_powersetCard,
    Finset.card_powersetCard,Finset.card_erase_of_mem ht'',a,c,nine]
  decide

#print axioms Formal384b.H12Two.plainRow
#print axioms Formal384b.H12Two.sharedCount
end Formal384b.H12Two
