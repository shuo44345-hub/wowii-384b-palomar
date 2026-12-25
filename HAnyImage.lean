module

public import H12TrimLeaf
public import H12TrimProjection

@[expose] public section

namespace Formal384b.HubImage
open H12Trim (Rigid leafGraph leafRank tipDegree earDegree leafSub enumerated projectDegree fullSpectrum)
open H12RealRank (relabel rankTransfer)
open H11SinglePendant (actualHigh actualHighCard memHigh)
variable {n m : Nat} {G : Graph n} {H : Finset (Fin n)}

/-- The comparison graph is not assumed to remain connected.
    Its spectrum, leaf and ear are all native graph quantities. -/
structure Image (G : Graph n) (m : Nat) where
  B : Graph m
  r : Fin m ↪ Fin n
  tip : Fin m
  ear : Fin m
  q : triangleValueCount B = m
  leaf : B.degree tip = 1
  deg : B.degree ear = 2
  zero : B.trianglesAt tip = 0
  one : B.trianglesAt ear = 1
  inj : Function.Injective B.trianglesAt
  sub : ∀ i j, B.adj i j = true → G.adj (r i) (r j) = true
  paid : ∀ i, i ≠ tip → ∀ j, j ≠ tip → B.adj i j = true →
    ∃ k, k ≠ tip ∧ B.adj i k = true ∧ B.adj j k = true

theorem build (A : Rigid G H) (size : H.card+1 = m)
    (s z x : Fin n) (hs : s ∈ H) (hz : z ∉ H) (sz : G.adj s z = true)
    (xh : x ∈ H) (xs : x ≠ s) (one : G.trianglesAt x = 1) :
    ∃ E : Image G m, E.r E.tip = z ∧ E.r E.ear = x ∧
      (∀ i, i ≠ E.tip → E.B.trianglesAt i = G.trianglesAt (E.r i)) ∧
      (∀ y, y ∈ insert z H ↔ ∃ i, E.r i = y) := by
  let L := leafGraph G H s z
  let S := insert z H
  have mcard : S.card = m := by rw [Finset.card_insert_of_notMem hz,size]
  obtain ⟨r,all⟩ := enumerated S mcard
  obtain ⟨t,rt⟩ := (all z).mp (Finset.mem_insert_self _ _)
  obtain ⟨u,ru⟩ := (all x).mp (Finset.mem_insert_of_mem xh)
  let B := relabel L r
  have leaf : B.degree t = 1 := by
    rw [projectDegree L S r all t,rt]
    exact tipDegree s z hs hz sz
  have ear : B.degree u = 2 := by
    rw [projectDegree L S r all u,ru]
    exact earDegree A s z x hz xh xs one
  have zero : B.trianglesAt t = 0 := by
    have bound := B.two_mul_trianglesAt_le_degree_product t
    rw [leaf] at bound
    omega
  have inside (i) (ne : i ≠ t) : r i ∈ H := by
    have mem := (all (r i)).mpr ⟨i,rfl⟩
    exact (Finset.mem_insert.mp mem).resolve_left (fun e => ne (r.injective (e.trans rt.symm)))
  have same (i) (ne : i ≠ t) : B.trianglesAt i = G.trianglesAt (r i) :=
    (rankTransfer L S r all i).trans (leafRank A s z (r i) (inside i ne))
  have pos (i) (it : i ≠ t) : 0 < B.trianglesAt i := by
    rw [same i it]
    exact A.pos _ (inside i it)
  have inj : Function.Injective B.trianglesAt := by
    intro i j eq
    by_cases it : i = t
    · by_cases jt : j = t
      · exact it.trans jt.symm
      · have p := pos j jt
        rw [← eq,it,zero] at p
        omega
    by_cases jt : j = t
    · have p := pos i it
      rw [eq,jt,zero] at p
      omega
    apply r.injective
    apply A.inj (inside i it) (inside j jt)
    exact (same i it).symm.trans (eq.trans (same j jt))
  have ut : u ≠ t := by
    intro eq
    have xz := ru.symm.trans ((congrArg r eq).trans rt)
    exact hz (xz ▸ xh)
  have first : B.trianglesAt u = 1 := by rw [same _ ut,ru,one]
  have onH (i j) (ih : r i ∈ H) (jh : r j ∈ H) :
      B.adj i j = (H12Trim.restrict G H).adj (r i) (r j) := by
    simp [B,relabel,L,leafGraph,ih,jh]
  have paid (i) (it : i ≠ t) (j) (jt : j ≠ t) (ij : B.adj i j = true) :
      ∃ k, k ≠ t ∧ B.adj i k = true ∧ B.adj j k = true := by
    have ih := inside i it
    have jh := inside j jt
    obtain ⟨w,wh,iw,jw⟩ := H12Trim.supportedEdges G H _ ih _ jh
      ((onH i j ih jh).symm.trans ij)
    obtain ⟨k,rk⟩ := (all w).mp (Finset.mem_insert_of_mem wh)
    have kh : r k ∈ H := rk.symm ▸ wh
    have kt : k ≠ t := fun e => hz (((congrArg r e).trans rt) ▸ kh)
    exact ⟨k,kt,(onH i k ih kh).trans (by rw [rk]; exact iw),
      (onH j k jh kh).trans (by rw [rk]; exact jw)⟩
  let E : Image G m := ⟨B,r,t,u,fullSpectrum B inj,leaf,ear,zero,first,inj,
    fun i j h => leafSub G H (s := s) (z := z) (u := r i) (v := r j) h,paid⟩
  exact ⟨E,rt,ru,same,all⟩

namespace Image
variable (E : Image G m)

theorem ne : E.ear ≠ E.tip := by
  intro eq
  have h := E.one
  rw [eq,E.zero] at h
  contradiction

theorem other (i) (it : i ≠ E.tip) (ie : i ≠ E.ear) : 3 ≤ E.B.degree i := by
  have hi := E.B.two_mul_trianglesAt_le_degree_product i
  have off0 : E.B.trianglesAt i ≠ 0 := fun h => it (E.inj (h.trans E.zero.symm))
  have off1 : E.B.trianglesAt i ≠ 1 := fun h => ie (E.inj (h.trans E.one.symm))
  by_contra small
  have cap := Nat.mul_le_mul (show E.B.degree i ≤ 2 by omega)
    (show E.B.degree i - 1 ≤ 1 by omega)
  omega

theorem highCount : E.B.highCount = m-2 := by
  have shape : actualHigh E.B = (Finset.univ.erase E.tip).erase E.ear := by
    ext i
    rw [memHigh]
    by_cases it : i = E.tip
    · subst i; simp [E.leaf]
    by_cases ie : i = E.ear
    · subst i; simp [E.deg]
    simp [it,ie,E.other i it ie]
  rw [← actualHighCard,shape,Finset.card_erase_of_mem (by simp [E.ne]),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  omega

theorem roots :
    ∃ a b, a ≠ b ∧ 3 ≤ E.B.degree a ∧ 3 ≤ E.B.degree b ∧ E.B.adj a b = true ∧
      ∀ i, E.B.adj E.ear i = true ↔ i = a ∨ i = b := by
  let H := Finset.univ.erase E.tip
  have low (i) (off : i ∉ H) : E.B.trianglesAt i = 0 := by
    have eq : i = E.tip := by simpa [H] using off
    exact eq.symm ▸ E.zero
  have p := H12ZeroStructure.supported E.B H low E.ear
  obtain ⟨a,ha,b,hb,ab⟩ := H12Hub.linkEdge E.B H E.ear (by rw [E.one]; decide) p
  obtain ⟨ah,ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨bh,eb⟩ := Finset.mem_filter.mp hb
  have ne := H12Two.edgeNe E.B ab
  let N := Finset.univ.filter (fun i => E.B.adj E.ear i = true)
  have eq : ({a,b} : Finset (Fin m)) = N := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ea⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eb⟩))
    have count : N.card = 2 := (EdgeSplit.degreeEq E.B E.ear).symm.trans E.deg
    rw [count]; simp [ne]
  refine ⟨a,b,ne,E.other a (Finset.mem_erase.mp ah).1 (H12Two.edgeNe E.B ea).symm,
    E.other b (Finset.mem_erase.mp bh).1 (H12Two.edgeNe E.B eb).symm,ab,?_⟩
  intro i
  have h : i ∈ N ↔ i = a ∨ i = b := by rw [← eq]; simp
  simpa [N] using h

#print axioms Formal384b.HubImage.build
#print axioms Formal384b.HubImage.Image.highCount
#print axioms Formal384b.HubImage.Image.roots
end Image
end Formal384b.HubImage
