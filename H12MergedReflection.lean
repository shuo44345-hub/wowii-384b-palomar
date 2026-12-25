module

public import H12MergedCanonical

@[expose] public section
namespace H12Merged
open H12Profile1026Emitter (V Signed CNF P N eid base holds sat truth numeric sideIn sideOut
  gwid degree degreePull keeperBack badWord baseFromActual)
open H12LexMinMatrix (Graph pull)
open H12ExactKeeperClauses (FiveKeep)

private theorem agreeSat {new old : Nat → Bool} {c : List Signed}
    (same : ∀ l ∈ c, new l.2 = old l.2) (good : sat old c) : sat new c := by
  obtain ⟨l,hl,lit⟩ := good
  refine ⟨l,hl,?_⟩
  simpa only [truth,same l hl] using lit

private theorem eBound : ∀ x y : V, eid x y ≤ 2071 := by decide

private theorem changeNumeric {new old : Nat → Bool}
    (same : ∀ i, i ≤ 2071 → new i = old i) (oldN : numeric old) : numeric new := by
  constructor
  · intro d hd
    apply agreeSat _ (oldN.1 d hd)
    intro l hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    have dx : d x = false := by simpa using (List.mem_filter.mp hx).2
    exact same _ ((H12WitnessIDs.gateBounds hd dx).2)
  · intro d hd x hx y z yz dy dz
    apply agreeSat _ (oldN.2 d hd x hx y z yz dy dz)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact same _ ((H12WitnessIDs.gateBounds hd hx).2)
    · exact same _ (eBound x y)
    · exact same _ (eBound x z)



theorem pinsGood (w : Nat → Bool) (G : Graph)
    (edge : ∀ i j : V, i ≠ j → w (eid i j) = G i j)
    (a : G 0 2 = true) (b : G 0 3 = true) (c : G 2 3 = true)
    (d : G 1 2 = false) : holds w pins := by
  have e1 : w 2 = true := (edge 0 2 (by decide)).trans a
  have e2 : w 3 = true := (edge 0 3 (by decide)).trans b
  have e3 : w 20 = true := (edge 2 3 (by decide)).trans c
  have e4 : w 11 = false := (edge 1 2 (by decide)).trans d
  simp [holds,pins,sat,truth,P,N,e1,e2,e3,e4]

/-- From the real triangle 0,2,3 and nonedge 1,2, reflect a counterexample
    without requiring any values for the other 50 graph edges. -/
theorem pinnedReflection (G : Graph) (sym : ∀ i j, G i j = G j i)
    (loop : ∀ i, G i i = false) (adj : G 0 1 = true)
    (mn : ∀ x, 3 ≤ degree G x)
    (a : G 0 2 = true) (b : G 0 3 = true) (c : G 2 3 = true) (d : G 1 2 = false)
    (no : ¬ FiveKeep G) : ∃ out, holds out full := by
  obtain ⟨σ,f0,f1,f2,f3,order⟩ := representative G sym
  let F := pull G σ
  have noF : ¬ FiveKeep F := fun t => no (keeperBack G σ f0 f1 t)
  obtain ⟨w,edges,bad⟩ := badWord F (fun i j => sym _ _) (fun i => loop _) noF
  obtain ⟨fix,ok⟩ := incidenceLexEmits w (physicalOrder F order w edges)
  let out := extendLex w
  have actual : ∀ i j : V, i ≠ j → out (eid i j) = F i j := fun i j ne =>
    (fix _ (eBound i j)).trans (edges i j ne)
  have m : ∀ x, 3 ≤ degree F x := by
    intro x
    rw [degreePull]
    exact mn _
  have initial := baseFromActual out F actual
    (by simpa only [F,pull,f0,f1] using adj) m (changeNumeric fix bad)
  have units := pinsGood out F actual
    (by simpa only [F,pull,f0,f2] using a)
    (by simpa only [F,pull,f0,f3] using b)
    (by simpa only [F,pull,f2,f3] using c)
    (by simpa only [F,pull,f1,f2] using d)
  refine ⟨out,?_⟩
  intro row hr
  simp only [full,List.append_assoc,List.mem_append] at hr
  rcases hr with h|h|h
  · exact initial row h
  · exact units row h
  · exact ok row h

#print axioms H12Merged.pinnedReflection
end H12Merged
