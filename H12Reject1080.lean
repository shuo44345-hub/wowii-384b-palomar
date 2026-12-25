module

public import H12Core1080Certificate
public import H12Profile1080Emitter

@[expose] public section
namespace H12Profile1080
open H12Profile1026Emitter (V Signed CNF P N eid pairs base keepRows outs wid keeperBlock degreeBlock holds)
open H12Core1080

def keepAt (D : List V) : CNF :=
  ((outs D).flatMap (fun x => (pairs D).map (fun yz =>
    [N (wid D x),N (eid x yz.1),N (eid x yz.2)]))) ++
  [(outs D).map (fun x => P (wid D x))]
def selected : List V := [0,1,2,9,10]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 64000 in
theorem witnessed : ∀ c ∈ signedCore, c ∈ keepAt selected ++ roles := by
  have h : signedCore.all (fun c => decide (c ∈ keepAt selected ++ roles)) = true := by
    decide +kernel
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem inFull : ∀ c ∈ signedCore, c ∈ full := by
  have d : selected ∈ keepRows := by decide +kernel
  intro c hc
  have mem := witnessed c hc
  simp only [full,base,List.append_assoc,List.mem_append] 
  rcases List.mem_append.mp mem with source | r
  · have ck : c ∈ keeperBlock := by
      change c ∈ keepRows.flatMap keepAt
      exact List.mem_flatMap.mpr ⟨selected,d,source⟩
    exact .inr (.inr (.inl ck))
  · exact .inr (.inr (.inr (.inl r)))

/-- Real accepted LRAT dependency cone implies rejection of the exact
    21,631-clause formula, by clause inclusion. No reflection assumption,
    checker assumption, digest assumption, or external assertion. -/
theorem reject1080 : ∀ w, ¬ holds w full := by
  intro w model
  exact noCore w (fun c hc => model c (inFull c hc))

#print axioms H12Profile1080.reject1080
end H12Profile1080
