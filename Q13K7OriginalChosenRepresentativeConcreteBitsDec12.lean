module

public import Q13K7AuthenticPackedRankTransportAlignedDec12
public import Q13K7AuthenticPackedTripleToNativeSevenBoolAlignedDec12
public import Q13K7AuthenticMasksFromActualGDec12
public import Q13K7ResidualMaximalCertifiedK43Dec12
public import Q13K7NativeRosterPermutationFromCoverDec12

@[expose] public section

/-! Avoid any covariance assumption for encoded triangle ranks: identify the
representative first, reindex actual original sites, and compute native ranks
again in the unchanged Graph 13. This also avoids inverse witness transport. -/
namespace Formal384b.K7ChosenRepresentative
abbrev Roster := Q13K7ActualMiddle.Roster
abbrev I := Fin 7
open K7MaxCertificate
open K7PhysicalBits (at7 val_at7)
theorem val_mem (i : I) : i.val∈sites := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false]
  omega
theorem at7_val (i : I) : at7 i.val=i := Fin.ext (val_at7 (val_mem i))

def rename {G : Graph 13} (F : Roster G) (s : I ≃ I) : Roster G :=
  { F with
    site := fun j => F.site (s.symm (at7 j)).val
    siteOff := fun i _ => F.siteOff _ (val_mem _)
    offC := fun i _ => F.offC _ (val_mem _)
    offD := fun i _ => F.offD _ (val_mem _)
    sep := by
      intro i hi j hj neq
      apply F.sep _ (val_mem _) _ (val_mem _)
      intro h
      have ij := congrArg Fin.val (s.symm.injective (Fin.ext h))
      exact neq (by simpa only [val_at7 hi,val_at7 hj] using ij)
    cover := by
      intro u
      rcases F.cover u with a|v|c|d|⟨i,hi,si⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl v)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (Or.inl d)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨(s (at7 i)).val,val_mem _,?_⟩)))
        simpa only [at7_val,Equiv.symm_apply_apply,val_at7 hi] using si }

/-- A certificate for one actual representative, plus its true adjacency
isomorphism to R, suffices. No global MiddleRowLaw, equating ranks of two
graphs, or assumption that a witness is already a physical keeper set. -/
theorem native_seven_of_matched_representative (G : Graph 13) (F : Roster G)
    (leaf : G.degree F.z=1)
    (ear : ∀u,G.adj F.v u=true → u=F.a ∨ u=F.b)
    (off : ∀i∈sites,G.adj (F.site i) F.a=false ∧ G.adj (F.site i) F.b=false)
    (high : ∀i∈sites,4≤G.trianglesAt (F.site i))
    (A U V : List M) (certificate : Certified A U V=true) (s : I ≃ I)
    (matched : ∀x y:I,G.adj (F.site x.val) (F.site y.val)=edge A (s x).val (s y).val) :
    ∃ S,Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6 := by
  let K := rename F s
  have rost := K7RosterPermutation.actual_roster_perm K.a K.b K.z K.v K.c K.d K.site K.cover
  obtain ⟨_,C,D,_,cm0,dm0⟩ := K7PhysicalBits.masks_from_native_G G K.c K.d
    (fun i : I => K.site i.val)
  have cm (i : Nat) (hi : i∈sites) : G.adj K.c (K.site i)=bit C i := by
    change G.adj K.c (K.site i)=C.val.testBit i
    have si := congrArg K.site (val_at7 (i:=i) hi)
    exact (congrArg (G.adj K.c) si.symm).trans (cm0 i hi)
  have dm (i : Nat) (hi : i∈sites) : G.adj K.d (K.site i)=bit D i := by
    change G.adj K.d (K.site i)=D.val.testBit i
    have si := congrArg K.site (val_at7 (i:=i) hi)
    exact (congrArg (G.adj K.d) si.symm).trans (dm0 i hi)
  have real (i : Nat) (hi : i∈sites) (j : Nat) (hj : j∈sites) :
      G.adj (K.site i) (K.site j)=edge A i j := by
    change G.adj (F.site (s.symm (at7 i)).val) (F.site (s.symm (at7 j)).val)=edge A i j
    have h := matched (s.symm (at7 i)) (s.symm (at7 j))
    have hi' : (s (s.symm (at7 i))).val=i := (congrArg Fin.val (s.apply_symm_apply (at7 i))).trans (val_at7 hi)
    have hj' : (s (s.symm (at7 j))).val=j := (congrArg Fin.val (s.apply_symm_apply (at7 j))).trans (val_at7 hj)
    exact h.trans (congrArg₂ (edge A) hi' hj')
  have floors (i : Nat) (hi : i∈sites) : 4≤rank A C D i := by
    have away := off _ (val_mem (s.symm (at7 i)))
    have above := high _ (val_mem (s.symm (at7 i)))
    have na : K.site i≠K.a := by intro h; exact K.siteOff i hi (by simp [h])
    have nb : K.site i≠K.b := by intro h; exact K.siteOff i hi (by simp [h])
    have eq : G.trianglesAt (K.site i)=rank A C D i :=
      K7PhysicalRank.native_original_as_packed G K.a K.b K.z K.v K.c K.d K.site
        rost leaf ear ((G.symm _ _).trans K.dc) i hi away.1 away.2 na nb A C D real cm dm
    rw [←eq]
    exact above
  exact K.original_seven_of_packed_law A C D (fun i hi => (cm i hi).symm)
    (fun i hi => (dm i hi).symm) (fun i hi j hj => (real i hi j hj).symm)
    (law_of_certified A U V certificate C D floors)
#print axioms rename
#print axioms native_seven_of_matched_representative
end Formal384b.K7ChosenRepresentative
