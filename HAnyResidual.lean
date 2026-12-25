module

public import HAnyImage
public import HAnyBasic

@[expose] public section

namespace Formal384b.HubImage
open H11SinglePendant (actualHigh actualHighCard memHigh)
open HubPath (hard obstruction crossing rigid spare)
variable {n m : Nat} {G : Graph n}

/-- Exact omission transport; the comparison graph need not be connected. -/
theorem pull (G : Graph n) (B : Graph m) (r : Fin m ↪ Fin n)
    (sub : ∀ i j, B.adj i j = true → G.adj (r i) (r j) = true)
    (X : VertexSet m) (ok : Omittable B X) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = cardinal X := by
  let J := (List.finRange m).filter X
  let M := J.toFinset.map r
  let O : VertexSet n := fun v => decide (v ∈ M)
  have mapped (i) : r i ∈ M ↔ X i = true := by
    change r i ∈ J.toFinset.map r ↔ _
    rw [Finset.mem_map']
    simp [J]
  have size : cardinal O = cardinal X := by
    let L := (List.finRange n).filter O
    have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
    have jd : J.Nodup := List.filter_sublist.nodup (List.nodup_finRange m)
    have same : L.toFinset = M := by ext y; simp [L,O]
    change L.length = cardinal X
    rw [← List.toFinset_card_of_nodup nd,same]
    exact (Finset.card_map r).trans (List.toFinset_card_of_nodup jd)
  have om : Omittable G O := by
    intro x hx
    have xm : x ∈ M := of_decide_eq_true hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp xm
    obtain ⟨u,v,ne,a,b,c,e⟩ := ok i ((mapped _).mp xm)
    exact ⟨r u,r v,fun h => ne (r.injective h),sub _ _ a,sub _ _ b,
      by simp [O,mapped,c],by simp [O,mapped,e]⟩
  exact ⟨O,om,size⟩

def Remote (E : Image G m) (i : Fin m) : Prop :=
  i ≠ E.tip ∧ i ≠ E.ear ∧ E.B.adj E.ear i ≠ true ∧
    (∀ j, E.B.adj E.ear j = true → E.B.adj i j ≠ true)

/-- A failed original graph with no low triangle projects to a
    full-spectrum failed graph on h+1 vertices.  The new graph has
    an actual leaf and an ordinary ear, and the original has a genuine
    extra edge from that ear to a vertex remote from its two roots.
    No implication about connectedness of the image is used here. -/
theorem residual (G : Graph n) (ord : 2 < n) (con : Connected G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (bad : ¬ gammaTwo G ≤ n - (triangleValueCount G+1)/2) :
    ∃ E : Image G (G.highCount+1),
      (¬ gammaTwo E.B ≤ (G.highCount+1) - (triangleValueCount E.B+1)/2) ∧
      (∀ i, E.B.trianglesAt i = G.trianglesAt (E.r i)) ∧
      ∃ i, Remote E i ∧ G.adj (E.r E.ear) (E.r i) = true := by
  obtain ⟨_,high,q⟩ := hard G ord con bad
  obtain ⟨x,xh,one,closed⟩ := obstruction G con high q zero (fun S => bad S.2.2)
  obtain ⟨s,z,hs,hz,sz⟩ := crossing G con high q
  have xs : x ≠ s := by
    intro eq
    subst x
    have h := closed z sz
    omega
  have zh : z ∉ actualHigh G := by rw [memHigh]; omega
  have low (v) (h : v ∉ actualHigh G) : G.trianglesAt v = 0 := by
    rw [memHigh] at h
    exact zero v (by omega)
  have A := rigid G (actualHigh G) (by rw [actualHighCard]; exact q) low
  obtain ⟨E,tip,ear,same,all⟩ := build A (m := G.highCount+1) (by rw [actualHighCard])
    s z x ((memHigh G _).mpr hs) zh sz ((memHigh G _).mpr xh) xs one
  have fail : ¬ gammaTwo E.B ≤ (G.highCount+1) - (triangleValueCount E.B+1)/2 := by
    intro good
    obtain ⟨X,ok,goal⟩ := (target_iff_omittable E.B).mp good
    obtain ⟨O,om,count⟩ := pull G E.B E.r E.sub X ok
    have cap := H12Bare.count_le G (actualHigh G) low
    rw [actualHighCard] at cap
    rw [E.q] at goal
    exact bad ((target_iff_omittable G).mpr ⟨O,om,by omega⟩)
  have ranks (i) : E.B.trianglesAt i = G.trianglesAt (E.r i) := by
    by_cases it : i = E.tip
    · rw [it,tip,E.zero,zero z hz]
    exact same i it
  obtain ⟨w,wh,xw,nw⟩ := spare A x ((memHigh G x).mpr xh) xh one
    (fun y h => (memHigh G y).mpr (closed y h))
  obtain ⟨i,ri⟩ := (all w).mp (Finset.mem_insert_of_mem wh)
  have ne : i ≠ E.ear := by
    intro e
    exact H12Two.edgeNe G xw (ear.symm.trans ((congrArg E.r e.symm).trans ri))
  have nz : i ≠ E.tip := by
    intro e
    have eq := ri.symm.trans ((congrArg E.r e).trans tip)
    exact zh (eq ▸ wh)
  have non (j) (ej : E.B.adj E.ear j = true) (ij : E.B.adj i j = true) : False := by
    have xt := E.sub E.ear j ej
    have wt := E.sub i j ij
    rw [ear] at xt
    rw [ri] at wt
    exact nw (H12Trim.keep G (actualHigh G) xw ((memHigh G _).mpr (closed _ xt)) xt wt)
  refine ⟨E,fail,ranks,i,⟨nz,ne,?_,non⟩,by rw [ear,ri]; exact xw⟩
  intro hit
  obtain ⟨k,_,ek,ik⟩ := E.paid E.ear E.ne i nz hit
  exact non k ek ik

#print axioms Formal384b.HubImage.pull
#print axioms Formal384b.HubImage.residual
end Formal384b.HubImage
