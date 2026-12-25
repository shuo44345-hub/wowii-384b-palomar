module

public import HEvenFragileDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {a c u v : Fin n}

namespace Counter
variable (C : Counter m G A B)
include C

theorem fragileRanks {x y : Fin n} (fx : x ∈ fragile G A) (ya : y ∈ A)
    (edge : G.adj x y = true) : G.trianglesAt x ≤ G.trianglesAt y := by
  have low := C.pack.low y (C.leftIn ya)
  by_cases small : G.trianglesAt x ≤ 2
  · exact small.trans low
  apply fullLower G x y edge
  rw [(C.shape x fx).2.2.1]
  omega

theorem apartFragile {x y : Fin n} (fx : x ∈ fragile G A) (fy : y ∈ fragile G A) :
    G.adj x y ≠ true := by
  intro edge
  have xa := fragIn G A fx
  have ya := fragIn G A fy
  have a := C.fragileRanks fx ya edge
  have b := C.fragileRanks fy xa ((G.symm _ _).trans edge)
  exact edgeNe G edge (C.ranks xa ya (Nat.le_antisymm a b))

end Counter

/-- The two fragile vertices are a,c, of ranks three and two, with
distinct same-side mates u,v. -/
structure Same (m : Nat) (G : Graph n) (A B : Nodes n) (a c u v : Fin n) : Prop where
  C : Counter m G A B
  left : fragile G A = {a,c}
  none : (fragile G B).card = 0
  ac : a ≠ c
  top : G.trianglesAt a = 3
  ua : u ∈ A
  va : v ∈ A
  au : G.adj a u = true
  cv : G.adj c v = true

theorem makeSame (C : Counter m G A B) (two : (fragile G A).card = 2)
    (none : (fragile G B).card = 0) :
    ∃ a c u v, Same m G A B a c u v := by
  obtain ⟨x,y,xy,pair⟩ := Finset.card_eq_two.mp two
  have fx : x ∈ fragile G A := by rw [pair]; simp
  have fy : y ∈ fragile G A := by rw [pair]; simp
  have xa := fragIn _ _ fx
  have ya := fragIn _ _ fy
  have diff : G.trianglesAt x ≠ G.trianglesAt y := fun e => xy (C.ranks xa ya e)
  have lx := C.pack.low x (C.leftIn xa)
  have ly := C.pack.low y (C.leftIn ya)
  obtain ⟨dx,_,_,hx⟩ := C.shape x fx
  obtain ⟨dy,_,_,hy⟩ := C.shape y fy
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < degreeOn G A x by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < degreeOn G A y by omega)
  obtain ⟨ua,xu⟩ := Finset.mem_filter.mp hu
  obtain ⟨va,yv⟩ := Finset.mem_filter.mp hv
  by_cases high : G.trianglesAt x = 3
  · exact ⟨x,y,u,v,C,pair,none,xy,high,ua,va,xu,yv⟩
  · have eq : ({x,y} : Nodes n) = {y,x} := by
      ext z
      simp [or_comm]
    exact ⟨y,x,v,u,C,pair.trans eq,none,xy.symm,by omega,va,ua,yv,xu⟩

def middle (A : Nodes n) (a c u v : Fin n) := A \ {a,c,u,v}
def spare (G : Graph n) (B : Nodes n) (a c : Fin n) := B \ (nbr G B a ∪ nbr G B c)

namespace Same
variable (S : Same m G A B a c u v)
include S

theorem fa : a ∈ fragile G A := by rw [S.left]; simp
theorem fc : c ∈ fragile G A := by rw [S.left]; simp
theorem aa : a ∈ A := fragIn _ _ S.fa
theorem ca : c ∈ A := fragIn _ _ S.fc
theorem auNe : a ≠ u := edgeNe G S.au
theorem cvNe : c ≠ v := edgeNe G S.cv
theorem noAC : G.adj a c ≠ true := S.C.apartFragile S.fa S.fc
theorem noCA : G.adj c a ≠ true := S.C.apartFragile S.fc S.fa
theorem avNe : a ≠ v := by
  intro e
  subst v
  exact S.noCA S.cv
theorem cuNe : c ≠ u := by
  intro e
  subst u
  exact S.noAC S.au
theorem uv : u ≠ v := by
  intro e
  subst v
  have t := S.C.allThin S.none u S.ua
  exact S.ac (t _ _ ((G.symm _ _).trans S.au) ((G.symm _ _).trans S.cv)
    (S.C.outside S.aa) (S.C.outside S.ca))

theorem centerSizeA : (nbr G B a).card = 2 := (S.C.shape a S.fa).2.1
theorem centerSizeC : (nbr G B c).card = 2 := (S.C.shape c S.fc).2.1

theorem middleSize : (middle A a c u v).card = m-4 := by
  have sub : ({a,c,u,v} : Nodes n) ⊆ A := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact S.aa
    · exact S.ca
    · exact S.ua
    · exact S.va
  have four : ({a,c,u,v} : Nodes n).card = 4 := by
    simp [S.ac,S.auNe,S.avNe,S.cuNe,S.cvNe,S.uv]
  unfold middle
  rw [Finset.card_sdiff_of_subset sub,S.C.size,four]

theorem topEdge {y z : Fin n} (hy : y ∈ nbr G B a) (hz : z ∈ nbr G B a)
    (ne : y ≠ z) : G.adj y z = true := by
  have clique := fullLink G Finset.univ a (Finset.mem_univ _)
    (fun _ _ _ _ _ => Finset.mem_univ _) (by
      rw [degreeAll,(S.C.shape _ S.fa).2.2.1,S.top])
  exact clique y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩)
    z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩) ne

theorem bottomMate {q r : Fin n} (hq : q ∈ nbr G B c) (hr : r ∈ nbr G B c)
    (ne : q ≠ r) (missing : G.adj q r ≠ true) : G.adj q v = true := by
  obtain ⟨qb,cq⟩ := Finset.mem_filter.mp hq
  obtain ⟨rb,cr⟩ := Finset.mem_filter.mp hr
  have qv : q ≠ v := fun e => S.C.outside S.va (e ▸ qb)
  have vr : v ≠ r := fun e => S.C.outside S.va (e.symm ▸ rb)
  have eq : nbr G Finset.univ c = {q,v,r} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact cq
      · exact S.cv
      · exact cr
    · change degreeOn G Finset.univ c ≤ _
      rw [degreeAll,(S.C.shape c S.fc).2.2.1]
      simp [qv,ne,vr]
  have low := S.C.pack.low c (S.C.leftIn S.ca)
  rw [trueRank,eq,tripleEdges G q v r qv ne vr,bitOff _ _ _ missing] at low
  by_contra fail
  rw [bitOff _ _ _ fail] at low
  have le := bitLe G v r
  omega

end Same
#print axioms makeSame
#print axioms Same.middleSize
#print axioms Same.bottomMate
end Formal384b.H11Strict.Even
