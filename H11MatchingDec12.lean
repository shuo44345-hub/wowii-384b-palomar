module

public import H11ContactBudgetDec12

@[expose] public section

namespace Formal384b.H11Reserve
open H11SinglePendant H11Rank
variable {n : Nat}

theorem contactMem (G : Graph n) (L : Finset (Fin n)) (v : Fin n)
    (hi : 3 ≤ G.degree v) (k : Nat) (pos : 0 < k) (many : k ≤ degreeOn G L v) :
    v ∈ repeatHigh G L k := by
  obtain ⟨t,h⟩ := Finset.card_pos.mp (show 0 < (L.filter (fun t => G.adj v t = true)).card
    from pos.trans_le many)
  obtain ⟨tl,vt⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨(memHigh G _).mpr hi,t,tl,(G.symm _ _).trans vt⟩,many⟩

theorem shortMem (G : Graph n) (L : Finset (Fin n)) (a b : Fin n)
    (al : a ∈ L) (two : G.degree a = 2) (low : G.degree b ≤ 2)
    (ab : G.adj a b = true) : a ∈ shortLow G L := by
  let N := (touches G L).filter (fun y => G.adj a y = true)
  have out : b ∉ N := by
    intro h
    have hi := (memHigh G b).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    omega
  have bound := degreeLower G a (insert b N) (by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | tn
    · exact ab
    · exact (Finset.mem_filter.mp tn).2)
  rw [Finset.card_insert_of_notMem out,two] at bound
  exact Finset.mem_filter.mpr ⟨al,show N.card ≤ 1 by omega⟩

/-- Any independent collection of degree-two vertices touching
    one low neighbor has distinct high endpoints. -/
theorem uniqueContact (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (L : Finset (Fin n)) (two : ∀ t ∈ L, G.degree t = 2)
    (ind : ∀ t ∈ L, ∀ v ∈ L, G.adj t v ≠ true)
    (a b : Fin n) (al : a ∈ L) (low : G.degree b ≤ 2) (ab : G.adj a b = true)
    (s : Fin n) (hi : 3 ≤ G.degree s) :
    ∀ u ∈ L, ∀ v ∈ L, G.adj u s = true → G.adj v s = true → u = v := by
  have defect := (contactBudget G L bad two ind).1
  have pos := Finset.card_pos.mpr ⟨a,shortMem G L a b al (two a al) low ab⟩
  intro u ul v vl us vs
  by_contra ne
  have many : 2 ≤ degreeOn G L s := by
    have sub : ({u,v} : Finset (Fin n)) ⊆ L.filter (fun y => G.adj s y = true) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨ul,(G.symm _ _).trans us⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨vl,(G.symm _ _).trans vs⟩))
    simpa [degreeOn,ne] using Finset.card_le_card sub
  have again := Finset.card_pos.mpr ⟨s,contactMem G L s hi 2 (by decide) many⟩
  omega

def Dual (G : Graph n) (a : Fin n) : Prop :=
  G.degree a = 2 ∧ ∀ v, G.adj a v = true → 3 ≤ G.degree v

noncomputable def duals (G : Graph n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Dual G)

theorem memDual (G : Graph n) (t : Fin n) : t ∈ duals G ↔ Dual G t := by
  classical
  simp [duals]

theorem dualBudget (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) :
    (repeatHigh G (duals G) 2).card ≤ 1 ∧
    (∀ s, 3 ≤ G.degree s → degreeOn G (duals G) s ≤ 2) ∧
    2 * (duals G).card ≤ G.highCount + 1 := by
  obtain ⟨sum,zero,bound⟩ := contactBudget G (duals G) bad
    (fun t ht => ((memDual G t).mp ht).1)
    (fun t ht u hu tu => by
      have hi := ((memDual G t).mp ht).2 u tu
      have two := ((memDual G u).mp hu).1
      omega)
  refine ⟨by omega,?_,bound⟩
  intro s sh
  by_contra many
  have pos := Finset.card_pos.mpr
    ⟨s,contactMem G (duals G) s sh 3 (by decide) (by omega)⟩
  omega

/-- If there is a low-low edge at a degree-two vertex a, all degree-two
    sites with two high neighbors cut out a matching, disjoint also from
    the high contact at a. No triangle, order or connectivity premise. -/
theorem mixedMatching (G : Graph n)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2)
    (a b : Fin n) (da : G.degree a = 2) (db : G.degree b ≤ 2) (ab : G.adj a b = true)
    (s : Fin n) (hi : 3 ≤ G.degree s) :
    ∀ u v, (u = a ∨ Dual G u) → (v = a ∨ Dual G v) →
      G.adj u s = true → G.adj v s = true → u = v := by
  let L := insert a (duals G)
  have mem (u : Fin n) : u ∈ L ↔ u = a ∨ Dual G u := by
    simp only [L,Finset.mem_insert,memDual]
  have two (u : Fin n) (ul : u ∈ L) : G.degree u = 2 :=
    ((mem u).mp ul).elim (fun eq => eq.symm ▸ da) (fun d => d.1)
  have ind (u : Fin n) (ul : u ∈ L) (v : Fin n) (vl : v ∈ L) : G.adj u v ≠ true := by
    intro uv
    rcases (mem u).mp ul with rfl | du
    · rcases (mem v).mp vl with rfl | dv
      · exact edgeNe G uv rfl
      · have hi' := dv.2 _ ((G.symm _ _).trans uv)
        omega
    · have hi' := du.2 _ uv
      have dv := two v vl
      omega
  intro u v hu hv
  exact uniqueContact G bad L two ind a b (Finset.mem_insert_self _ _) db ab s hi
    u ((mem u).mpr hu) v ((mem v).mpr hv)

#print axioms uniqueContact
#print axioms dualBudget
#print axioms mixedMatching
end Formal384b.H11Reserve
