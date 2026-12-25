module

public import Q13K7OutsideDefsDec12
public import Q13K7IntegratedAtlasAstraDec12

@[expose] public section

namespace Formal384b.K7Outside
open K7AtlasCover
open K7AssemblyData
open K7Integrated (JobsOK AtlasFacts six_covered)
set_option maxRecDepth 18000
set_option maxHeartbeats 700000

def JobsValid (jobs : List Job) : Prop := ∀ j ∈ jobs, verifyJob j = true
def SupplementalAtlas : Prop := ∃ jobs : List Job,
  jobs.map Prod.fst = jobs7A ++ jobs7B ∧ JobsValid jobs

theorem noMore : JobsValid [] := by
  intro _ h
  exact False.elim (List.not_mem_nil h)
theorem addMore {j : Job} {tail : List Job}
    (head : verifyJob j = true) (rest : JobsValid tail) : JobsValid (j::tail) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq | hy
  · subst x
    exact head
  · exact rest x hy

theorem old_and_new (prior : AtlasFacts) (supp : SupplementalAtlas)
    (m : Nat) (hm : m ∈ cat6) :
    ∃ os cs, rowOK 6 m cat7 os = true ∧ verifyJob ((m,os),cs) = true := by
  have ids : (jobs7A ++ jobs7B).map Prod.fst = cat6 := by rfl
  rw [← ids] at hm
  obtain ⟨⟨u,os⟩,mem,eq⟩ := List.mem_map.mp hm
  change u = m at eq
  subst m
  have old : rowOK 6 u cat7 os = true := by
    rcases List.mem_append.mp mem with h | h
    · exact prior.stage7A _ h
    · exact prior.stage7B _ h
  obtain ⟨jobs,idjobs,done⟩ := supp
  rw [← idjobs] at mem
  obtain ⟨⟨j,cs⟩,hj,same⟩ := List.mem_map.mp mem
  change j = (u,os) at same
  subst j
  exact ⟨os,cs,old,done _ hj⟩

theorem positive_entry (old : Nat) (p : List Bool) (targets : List Nat) (code : Nat)
    (positive : code ≠ 0) (ok : entryOK 6 old p targets code = true) :
    ∃ m ∈ targets, Nonempty (Iso (extensionBits 6 old p) (maskRel 7 m)) := by
  simp only [entryOK,positive,if_false,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨_,ok.1,⟨(isoOfMapOK _ _ _ ok.2).symm⟩⟩

theorem two_columns (old : Nat) (p : List Bool) (prior extra : Nat)
    (h : entryOK 6 old p cat7 prior = true)
    (s : supplement old p prior extra = true)
    (min2 : floorTwo (extensionBits 6 old p) = true) :
    ∃ m, (m ∈ cat7 ∨ m ∈ extraIDs) ∧
      Nonempty (Iso (extensionBits 6 old p) (maskRel 7 m)) := by
  by_cases used : prior = 0
  · by_cases miss : extra = 0
    · simp [supplement,used,miss,min2] at s
    · simp only [supplement,used,miss,if_pos,if_neg] at s
      obtain ⟨m,hm,iso⟩ := positive_entry _ _ _ _ miss s
      exact ⟨m,Or.inr hm,iso⟩
  · obtain ⟨m,hm,iso⟩ := positive_entry _ _ _ _ used h
    exact ⟨m,Or.inl hm,iso⟩

theorem minimum_transport {A B : Rel (Fin 7)} (p : Iso A B)
    (md : ∀ i, 2 ≤ (N A i).card) : floorTwo B = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  rw [actualFiniteCount]
  change 2 ≤ (N B i).card
  have h := neighbors_iso p (p.inv i)
  rw [p.right] at h
  exact le_trans (md _) h.le

/-- Reuse the six-vertex atlas and the actual positive columns of the
old seventh layer. No edge-count hypothesis or comparison is needed. -/
theorem all_seven_sites (prior : AtlasFacts) (supp : SupplementalAtlas)
    (G : Rel (Fin 7)) (sym : ∀ x y, G x y = G y x)
    (loop : ∀ x, G x x = false) (md : ∀ i, 2 ≤ (N G i).card) :
    ∃ m, (m ∈ cat7 ∨ m ∈ extraIDs) ∧ Nonempty (Iso G (maskRel 7 m)) := by
  let AO : Rel (Option (Fin 6)) := fun x y => G (joinLast x) (joinLast y)
  obtain ⟨old,ho,⟨q⟩⟩ := six_covered prior (strip AO) (fun x y => sym _ _) (fun x => loop _)
  let contact : Fin 6 → Bool := fun y => AO none (some (q.inv y))
  obtain ⟨p,hp,repr⟩ := allContactLists contact
  let iso := ((originalAsOption G).trans (transportedExtension AO _ q
    (fun x y => sym _ _) (loop _))).trans (bitsAsExtension old contact p repr)
  obtain ⟨os,cs,h,s⟩ := old_and_new prior supp old ho
  let offset := (bitLists 6).idxOf p
  obtain ⟨m,hm,⟨r⟩⟩ := two_columns old p (os[offset]?.getD 0) (cs[offset]?.getD 0)
    ((List.all_eq_true.mp h) p hp) ((List.all_eq_true.mp s) p hp)
    (minimum_transport iso md)
  exact ⟨m,hm,⟨iso.trans r⟩⟩

#print axioms old_and_new
#print axioms two_columns
#print axioms minimum_transport
#print axioms all_seven_sites
end Formal384b.K7Outside
