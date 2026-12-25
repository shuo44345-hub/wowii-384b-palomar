module

public import Q13AllSevenDefsDec12
public import Q13K7OutsideAtlasReceiptDec12
public import Q13K7AstraAtlasReceiptDec12

@[expose] public section

namespace Formal384b.Q13AllSeven
open K7AtlasCover
open K7Outside (extras0 extras1 extra_first extra_second verifyJob supplement extraIDs positive_entry)
open K7Integrated (Covered six_covered allAtlasFacts)
open K7AssemblyData (jobs7A jobs7B cat6)
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000

def Rows (jobs : List LowJob) : Prop := ∀ j ∈ jobs, valid j = true
def LowFacts : Prop := ∃ jobs : List LowJob, jobs.map Prod.fst = extras0 ++ extras1 ∧ Rows jobs

theorem noLow : Rows [] := by
  intro _ h
  exact False.elim (List.not_mem_nil h)
theorem addLow {j : LowJob} {tail : List LowJob}
    (head : valid j = true) (rest : Rows tail) : Rows (j::tail) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq | hy
  · subst x
    exact head
  · exact rest _ hy

theorem three_rows (facts : LowFacts) (old : Nat) (ho : old ∈ cat6) :
    ∃ os cs rs, rowOK 6 old K7AssemblyData.cat7 os = true ∧
      verifyJob ((old,os),cs) = true ∧ valid (((old,os),cs),rs) = true := by
  have ids : (jobs7A ++ jobs7B).map Prod.fst = cat6 := by rfl
  rw [← ids] at ho
  obtain ⟨⟨u,os⟩,mem,eq⟩ := List.mem_map.mp ho
  change u = old at eq
  subst old
  have middle : rowOK 6 u K7AssemblyData.cat7 os = true := by
    rcases List.mem_append.mp mem with h | h
    · exact allAtlasFacts.stage7A _ h
    · exact allAtlasFacts.stage7B _ h
  have a : extras0.map Prod.fst = jobs7A := by rfl
  have b : extras1.map Prod.fst = jobs7B := by rfl
  rw [← a,← b,← List.map_append] at mem
  obtain ⟨⟨j,cs⟩,hj,same⟩ := List.mem_map.mp mem
  change j = (u,os) at same
  subst j
  have extra : verifyJob ((u,os),cs) = true := by
    rcases List.mem_append.mp hj with h | h
    · exact extra_first _ h
    · exact extra_second _ h
  obtain ⟨jobs,aligned,validity⟩ := facts
  rw [← aligned] at hj
  obtain ⟨⟨k,rs⟩,hk,same⟩ := List.mem_map.mp hj
  change k = ((u,os),cs) at same
  subst k
  exact ⟨os,cs,rs,middle,extra,validity _ hk⟩

theorem three_columns (old : Nat) (p : List Bool) (prior extra code : Nat)
    (h : entryOK 6 old p K7AssemblyData.cat7 prior = true)
    (s : supplement old p prior extra = true)
    (c : residual old p prior extra code = true) :
    ∃ m ∈ cat7, Nonempty (Iso (extensionBits 6 old p) (maskRel 7 m)) := by
  by_cases used : prior = 0
  · by_cases miss : extra = 0
    · simp only [residual,used,miss,if_pos] at c
      cases val : low7[code / 5040]? with
      | none => rw [val] at c; contradiction
      | some m =>
        rw [val] at c
        change mapOK (maskRel 7 m) (extensionBits 6 old p) (lexPerm 7 (code % 5040)) = true at c
        exact ⟨m,List.mem_append.mpr (Or.inr (List.mem_of_getElem? val)),
          ⟨(isoOfMapOK _ _ _ c).symm⟩⟩
    · simp only [supplement,used,miss,if_pos,if_neg] at s
      obtain ⟨m,hm,iso⟩ := positive_entry _ _ _ _ miss s
      exact ⟨m,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm))),iso⟩
  · obtain ⟨m,hm,iso⟩ := positive_entry _ _ _ _ used h
    exact ⟨m,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm))),iso⟩

/-- No minimum degree, no edge count, no input catalogue assumption. -/
theorem seven_all_of (facts : LowFacts) : Covered 7 cat7 := by
  intro G sym loop
  let AO : Rel (Option (Fin 6)) := fun x y => G (joinLast x) (joinLast y)
  obtain ⟨old,ho,⟨q⟩⟩ := six_covered allAtlasFacts (strip AO) (fun x y => sym _ _) (fun x => loop _)
  let contact : Fin 6 → Bool := fun y => AO none (some (q.inv y))
  obtain ⟨p,hp,repr⟩ := allContactLists contact
  let iso := ((originalAsOption G).trans (transportedExtension AO _ q
    (fun x y => sym _ _) (loop _))).trans (bitsAsExtension old contact p repr)
  obtain ⟨os,cs,rs,h,s,c⟩ := three_rows facts old ho
  let offset := (bitLists 6).idxOf p
  obtain ⟨m,hm,⟨r⟩⟩ := three_columns old p (os[offset]?.getD 0) (cs[offset]?.getD 0)
    (rs[offset]?.getD 0) ((List.all_eq_true.mp h) p hp) ((List.all_eq_true.mp s) p hp)
    ((List.all_eq_true.mp c) p hp)
  exact ⟨m,hm,⟨iso.trans r⟩⟩

#print axioms three_rows
#print axioms three_columns
#print axioms seven_all_of
end Formal384b.Q13AllSeven
