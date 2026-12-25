module

public import Q13K7OriginalChosenRepresentativeConcreteBitsDec12
public import Q13K7AtlasRowCoverageKernelSpacingDec12

@[expose] public section

namespace Formal384b.K7NativeAtlasHandoff
open K7MaxCertificate
abbrev I := Fin 7
def encodeOK (m : Nat) (A : List M) : Bool :=
  sites.all (fun i => !(edge A i i)) && pairs.zipIdx.all (fun z =>
    let p := z.1
    let t := m.testBit z.2
    (edge A p.1 p.2 == t) && (edge A p.2 p.1 == t))

/-- This is the actual atlas key. Membership of all 21 strict keys in the
kernel row certificate's actual literal zipIdx list is checked once. -/
def keyTable : Bool := (List.finRange 7).all fun i => (List.finRange 7).all fun j =>
  decide (i.val < j.val → ((i.val,j.val),K7AtlasCover.key 7 i.val j.val)∈pairs.zipIdx)
theorem keyTable_true : keyTable=true := by decide +kernel
theorem has_key (i j : I) (h : i.val<j.val) :
    ((i.val,j.val),K7AtlasCover.key 7 i.val j.val)∈pairs.zipIdx := by
  have r := (List.all_eq_true.mp keyTable_true) i (by simp)
  exact (of_decide_eq_true ((List.all_eq_true.mp r) j (by simp))) h

theorem atlas_edge_eq (m : Nat) (A : List M) (h : encodeOK m A=true) (i j : I) :
    K7AtlasCover.maskRel 7 m i j=edge A i.val j.val := by
  simp only [encodeOK,Bool.and_eq_true] at h
  have get (u v : I) (lt : u.val<v.val) :
      edge A u.val v.val=m.testBit (K7AtlasCover.key 7 u.val v.val) ∧
      edge A v.val u.val=m.testBit (K7AtlasCover.key 7 u.val v.val) := by
    have z := (List.all_eq_true.mp h.2) _ (has_key u v lt)
    simpa only [Bool.and_eq_true,beq_iff_eq] using z
  by_cases ij : i.val<j.val
  · simpa [K7AtlasCover.maskRel,K7AtlasCover.rawEdge,ij] using (get i j ij).1.symm
  · by_cases ji : j.val<i.val
    · simpa [K7AtlasCover.maskRel,K7AtlasCover.rawEdge,ij,ji] using (get j i ji).2.symm
    · have same : i=j := Fin.ext (by omega)
      subst j
      have dz := (List.all_eq_true.mp h.1) i.val (K7ChosenRepresentative.val_mem i)
      cases q : edge A i.val i.val <;> simp_all [K7AtlasCover.maskRel,K7AtlasCover.rawEdge]

theorem native_end_from_catalog_record (G : Graph 13) (F : Q13K7ActualMiddle.Roster G)
    (leaf : G.degree F.z=1) (ear : ∀u,G.adj F.v u=true → u=F.a ∨ u=F.b)
    (off : ∀i∈sites,G.adj (F.site i) F.a=false ∧ G.adj (F.site i) F.b=false)
    (high : ∀i∈sites,4≤G.trianglesAt (F.site i))
    (m : Nat) (A U V : List M)
    (canon : K7AtlasCover.Iso (fun i j:I => G.adj (F.site i.val) (F.site j.val)) (K7AtlasCover.maskRel 7 m))
    (record : (encodeOK m A && Certified A U V)=true) :
    ∃ S,Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6 := by
  simp only [Bool.and_eq_true] at record
  let s : I ≃ I := {toFun:=canon.to,invFun:=canon.inv,left_inv:=canon.left,right_inv:=canon.right}
  apply K7ChosenRepresentative.native_seven_of_matched_representative G F leaf ear off high A U V record.2 s
  intro x y
  exact (canon.adj x y).trans (atlas_edge_eq m A record.1 (s x) (s y))
#print axioms keyTable_true
#print axioms native_end_from_catalog_record
end Formal384b.K7NativeAtlasHandoff
