module

public import H12Reject1080
public import H12Physical1026
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace H12CommonSix
open H12Profile1026Emitter (V CNF P N eid base keeperBlock holds sat badWord keeperBack)
open H12LexMinMatrix (Graph pull)
open H12ExactKeeperClauses (FiveKeep)
open H12Profile1080 (selected keepAt)
open H12Core1080 (noCore signedCore)

def target : Finset V := {3,4,5,6,7,8}
def common (G : Graph) : Finset V :=
  Finset.univ.filter (fun x => G 0 x = true ∧ G 1 x = true)

theorem sixLabels (G : Graph) (loop : ∀ x, G x x = false)
    (six : 6 ≤ (common G).card) :
    ∃ σ : Equiv.Perm V, σ 0 = 0 ∧ σ 1 = 1 ∧ ∀ x ∈ target, σ x ∈ common G := by
  classical
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq six
  have size : target.card = S.card := by rw [cS]; decide
  let e : target ≃ S := Finset.equivOfCardEq size
  let f : V → V := fun x => if h : x ∈ target then (e ⟨x,h⟩).val else x
  have inside (x : V) (hx : x ∈ target) : f x ∈ common G := by
    have k := (e ⟨x,hx⟩).property
    simpa only [f,dif_pos hx] using hS k
  let A := insert (0:V) (insert (1:V) target)
  have outside (x : V) (hx : x ∈ A) (no : x ∉ target) : f x ∉ common G := by
    intro bad
    have w := (Finset.mem_filter.mp bad).2
    simp only [f,dif_neg no] at w
    simp only [A,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|h
    · simp [loop] at w
    · simp [loop] at w
    · exact no h
  have inj : Set.InjOn f A := by
    intro x hx y hy eq
    by_cases xt : x ∈ target
    · by_cases yt : y ∈ target
      · simp only [f,dif_pos xt,dif_pos yt] at eq
        exact congrArg Subtype.val (e.injective (Subtype.ext eq))
      · exact False.elim (outside y hy yt (eq ▸ inside x xt))
    · by_cases yt : y ∈ target
      · exact False.elim (outside x hx xt (eq.symm ▸ inside y yt))
      · simpa only [f,dif_neg xt,dif_neg yt] using eq
  have sub : A.image f ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq (by simp) sub inj
  have one : Function.Injective (fun i => (g i).val) := fun _ _ z => g.injective (Subtype.ext z)
  let σ : Equiv.Perm V := Equiv.ofBijective _ one.bijective_of_finite
  have he (x : V) (hx : x ∈ A) : σ x = f x := hg x hx
  refine ⟨σ,?_,?_,?_⟩
  · rw [he 0 (by simp [A])]
    exact dif_neg (by decide : (0:V) ∉ target)
  · rw [he 1 (by simp [A])]
    exact dif_neg (by decide : (1:V) ∉ target)
  · intro x hx
    rw [he x (by simp [A,hx])]
    exact inside x hx

def units : CNF := ([0,1] : List V).flatMap fun a =>
  ([3,4,5,6,7,8] : List V).map fun x => [P (eid a x)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 64000 in
private theorem coreIncluded : ∀ c ∈ signedCore, c ∈ keepAt selected ++ units := by
  have h : signedCore.all (fun c => decide (c ∈ keepAt selected ++ units)) = true := by
    decide +kernel
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 64000 in
theorem sixTrueKeeper (G : Graph) (sym : ∀ x y, G x y = G y x)
    (loop : ∀ x, G x x = false) (adj : G 0 1 = true)
    (mn : ∀ x, 3 ≤ H12Profile1026Emitter.degree G x)
    (six : 6 ≤ (common G).card) : FiveKeep G := by
  obtain ⟨σ,f0,f1,mapped⟩ := sixLabels G loop six
  let F := pull G σ
  apply keeperBack G σ f0 f1
  by_contra bad
  obtain ⟨v,edge,num⟩ := badWord F (fun x y => sym _ _) (fun i => loop _) bad
  have a : F 0 1 = true := by simpa only [F,pull,f0,f1] using adj
  have m : ∀ i, 3 ≤ H12Profile1026Emitter.degree F i := by
    intro i
    rw [H12Profile1026Emitter.degreePull]
    exact mn _
  have model := H12Profile1026Emitter.baseFromActual v F edge a m num
  have d : selected ∈ H12Profile1026Emitter.keepRows := by decide +kernel
  apply noCore v
  intro c hc
  change sat v c
  rcases List.mem_append.mp (coreIncluded c hc) with h | h
  · have ck : c ∈ keeperBlock := by
      change c ∈ H12Profile1026Emitter.keepRows.flatMap keepAt
      exact List.mem_flatMap.mpr ⟨selected,d,h⟩
    apply model c
    simp only [base,List.mem_append,ck,or_true]
  · obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    have inT : x ∈ target := by simpa [target] using hx
    have both := (Finset.mem_filter.mp (mapped x inT)).2
    have ne : b ≠ x := by
      intro eq
      subst x
      have nb : ∀ y ∈ ([0,1]:List V), y ∉ target := by decide
      exact nb b hb inT
    refine ⟨P (eid b x),by simp,?_⟩
    change v (eid b x) = true
    rw [edge b x ne]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · simpa only [F,pull,f0] using both.1
    · simpa only [F,pull,f1] using both.2

#print axioms H12CommonSix.sixLabels
#print axioms H12CommonSix.sixTrueKeeper
end H12CommonSix
