module

public import Q13K7AtlasStepCompactImportDec12
public import Q13K7AtlasFilterInvariantAstraDec12
public import Q13K7ExactCatalogToProofBankAlignedDec12
public import Q13K7CountedAtlasData0Dec12
public import Q13K7CountedAtlasData1Dec12
public import Q13K7CountedAtlasData2Dec12

@[expose] public section

/-! The two finite inputs are closed statements about the exact saved rows.
They are kept separate from all graph and normalization hypotheses. -/
namespace Formal384b.K7Integrated
open K7AssemblyData K7AtlasCover
open K7BankIdMatch (banks ok targetIDs)
open K7MaxCertificate (sites)
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def JobsOK (n : Nat) (targets : List Nat) (jobs : List (Nat × List Nat)) : Prop :=
  ∀ j ∈ jobs, rowOK n j.1 targets j.2 = true

structure AtlasFacts : Prop where
  stage1 : JobsOK 0 cat1 jobs1
  stage2 : JobsOK 1 cat2 jobs2
  stage3 : JobsOK 2 cat3 jobs3
  stage4 : JobsOK 3 cat4 jobs4
  stage5 : JobsOK 4 cat5 jobs5
  stage6 : JobsOK 5 cat6 jobs6
  stage7A : JobsOK 6 cat7 jobs7A
  stage7B : JobsOK 6 cat7 jobs7B

def KeeperFacts : Prop := ∀ g ∈ banks, g.all ok = true

theorem certified_old_masks (n : Nat) (prev targets : List Nat)
    (jobs : List (Nat × List Nat)) (ids : jobs.map Prod.fst = prev)
    (done : JobsOK n targets jobs) (m : Nat) (hm : m ∈ prev) :
    ∃ codes, rowOK n m targets codes = true := by
  rw [← ids] at hm
  obtain ⟨⟨u,codes⟩,hu,he⟩ := List.mem_map.mp hm
  change u = m at he
  subst m
  exact ⟨codes, done _ hu⟩

def Covered (n : Nat) (cat : List Nat) : Prop :=
  ∀ A : Rel (Fin n), (∀ x y, A x y = A y x) → (∀ x, A x x = false) →
    ∃ m ∈ cat, Nonempty (Iso A (maskRel n m))

theorem empty_covered : Covered 0 cat0 := by
  intro A _ _
  refine ⟨0, by simp [cat0], ⟨?_⟩⟩
  exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun i => Fin.elim0 i⟩

theorem advance {n : Nat} {prev targets : List Nat} {jobs : List (Nat × List Nat)}
    (old : Covered n prev) (done : JobsOK n targets jobs)
    (ids : jobs.map Prod.fst = prev) (early : n ≠ 6) : Covered (n+1) targets := by
  intro A sym loop
  exact from_checked_rows n prev targets old
    (certified_old_masks n prev targets jobs ids done) (passes_iso n)
    A sym loop (by simp [passes, early])

theorem six_covered (f : AtlasFacts) : Covered 6 cat6 := by
  have c1 := advance empty_covered f.stage1 rfl (by decide)
  have c2 := advance c1 f.stage2 rfl (by decide)
  have c3 := advance c2 f.stage3 rfl (by decide)
  have c4 := advance c3 f.stage4 rfl (by decide)
  have c5 := advance c4 f.stage5 rfl (by decide)
  exact advance c5 f.stage6 rfl (by decide)

theorem seven_covered (f : AtlasFacts) (A : Rel (Fin 7))
    (sym : ∀ x y, A x y = A y x) (loop : ∀ x, A x x = false)
    (pass : passes 6 A = true) : ∃ m ∈ targetIDs, Nonempty (Iso A (maskRel 7 m)) := by
  have done : JobsOK 6 cat7 (jobs7A ++ jobs7B) := by
    intro j hj
    rcases List.mem_append.mp hj with ha | hb
    · exact f.stage7A j ha
    · exact f.stage7B j hb
  have ids : (jobs7A ++ jobs7B).map Prod.fst = cat6 := by rfl
  have target_eq : cat7 = targetIDs := by rfl
  rw [←target_eq]
  exact from_checked_rows 6 cat6 cat7 (six_covered f)
    (certified_old_masks 6 cat6 cat7 _ ids done) (passes_iso 6) A sym loop pass

theorem passes_physical (A : Rel (Fin 7))
    (md : ∀ i, 2 ≤ (N A i).card) (lo : 11 ≤ (E A).card) (hi : (E A).card ≤ 13) :
    passes 6 A = true := by
  simp only [passes]
  change ((_ && _) && _) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, List.all_eq_true.mpr ?_⟩
  · exact le_trans lo (programEdges_eq_E A).ge
  · exact le_trans (programEdges_eq_E A).le hi
  · intro i _
    apply decide_eq_true
    rw [actualFiniteCount]
    exact md i

def induced (G : Graph 13) (F : Q13K7ActualMiddle.Roster G) : Rel (Fin 7) :=
  fun i j => G.adj (F.site i.val) (F.site j.val)

theorem original_seven (atlas : AtlasFacts) (keepers : KeeperFacts)
    (G : Graph 13) (F : Q13K7ActualMiddle.Roster G)
    (leaf : G.degree F.z = 1)
    (ear : ∀ u, G.adj F.v u = true → u = F.a ∨ u = F.b)
    (off : ∀ i ∈ sites, G.adj (F.site i) F.a = false ∧ G.adj (F.site i) F.b = false)
    (high : ∀ i ∈ sites, 4 ≤ G.trianglesAt (F.site i))
    (md : ∀ i, 2 ≤ (N (induced G F) i).card)
    (lo : 11 ≤ (E (induced G F)).card) (hi : (E (induced G F)).card ≤ 13) :
    ∃ S, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ 6 := by
  obtain ⟨m, hm, ⟨canon⟩⟩ := seven_covered atlas (induced G F)
    (fun i j => G.symm _ _) (fun i => G.loopless _) (passes_physical _ md lo hi)
  exact K7BankIdMatch.original_from_catalog_id G F leaf ear off high m hm canon keepers

#print axioms empty_covered
#print axioms six_covered
#print axioms seven_covered
#print axioms passes_physical
#print axioms original_seven
end Formal384b.K7Integrated
