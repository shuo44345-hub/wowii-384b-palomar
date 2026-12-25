module

public import HAnchorCutDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11Strict H11Reserve
variable {n : Nat} {G : Graph n} {P Q A B L M : Nodes n}

theorem twoGuards {x y z : Fin n} (ne : y ≠ z) (xy : G.adj x y = true)
    (xz : G.adj x z = true) (yo : y ∉ A) (zo : z ∉ A) : 2 ≤ off G A x := by
  have size : ({y,z} : Nodes n).card = 2 := by simp [ne]
  apply twoOff size
  · intro t h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact yo
    · exact zo
  · intro t h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact xy
    · exact xz

theorem Pads.disjoint (D : Pads G P L) (sub : A ⊆ actualHigh G) : Disjoint A L := by
  apply Finset.disjoint_left.mpr
  intro x xa xl
  have lo := D.two _ xl
  have hi := (memHigh _ _).mp (sub xa)
  omega

namespace Opt
variable (F : Opt G P Q A B)
include F

/-- A nonroot which cannot be flipped is the sole crossing contact
of an opposite root. A triangle on the contact edge supplies guard two. -/
theorem safe (C : Core G) (D : Pads G P L) (x : Fin n) (xa : x ∈ A) :
    2 ≤ off G A x := by
  by_cases pin : x ∈ P
  · obtain ⟨y,yb,xy⟩ := F.red x pin
    obtain ⟨t,tl,tx⟩ := D.paid x pin
    have out := Finset.disjoint_left.mp (D.disjoint F.toRule.high)
    have out' := Finset.disjoint_left.mp (D.disjoint F.toRule.swap.high)
    have yt : y ≠ t := by intro e; subst t; exact out' yb tl
    exact twoGuards yt xy ((G.symm _ _).trans tx) (F.toRule.swap.out yb) (fun ta => out ta tl)
  by_cases free : Movable G P Q A x
  · have le := F.balance x xa free
    have sub : B ⊆ Finset.univ \ A := fun y yb =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,F.toRule.swap.out yb⟩
    have cap : degreeOn G B x ≤ off G A x := degreeMono G sub x
    have eq := degreeOff G A x
    have hi := (memHigh G x).mp (F.toRule.high xa)
    omega
  have bind : ∃ y ∈ Q, ∀ z ∈ A, G.adj y z = true → z = x := by
    by_contra none
    apply free
    refine ⟨pin,?_⟩
    intro y yq
    by_contra fail
    apply none
    refine ⟨y,yq,?_⟩
    intro z za yz
    by_contra ne
    exact fail ⟨z,za,ne,yz⟩
  obtain ⟨y,yq,only⟩ := bind
  obtain ⟨w,wa,yw⟩ := F.blue y yq
  have wx := only w wa yw
  subst w
  obtain ⟨z,yz,xz⟩ := C.paid y x yw
  have zo : z ∉ A := fun za => edgeNe G xz (only z za yz).symm
  exact twoGuards (edgeNe G yz) ((G.symm _ _).trans yw) xz (F.toRule.swap.out (F.right yq)) zo

theorem omissions (C : Core G) (D : Pads G P L) (E : Pads G Q M) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = A.card + M.card ∧
      gammaTwo G ≤ n - (A.card + M.card) := by
  have dis := E.disjoint F.toRule.high
  have dis' := E.disjoint F.toRule.swap.high
  apply restrictOmit G (A ∪ M) (A.card + M.card) (by rw [Finset.card_union_of_disjoint dis])
  intro x hx
  rcases Finset.mem_union.mp hx with xa | xm
  · have count : 1 < (nbr G (Finset.univ \ A) x).card := F.safe C D x xa
    obtain ⟨y,hy,z,hz,ne⟩ := Finset.one_lt_card.mp count
    obtain ⟨yo,xy⟩ := Finset.mem_filter.mp hy
    obtain ⟨zo,xz⟩ := Finset.mem_filter.mp hz
    have keep (v : Fin n) (vo : v ∈ Finset.univ \ A) (xv : G.adj x v = true) : v ∉ A ∪ M :=
      fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp vo).2
        (fun vm => F.toRule.out xa (F.right (E.pin v vm x ((G.symm _ _).trans xv))))
    exact ⟨y,z,ne,xy,xz,keep y yo xy,keep z zo xz⟩
  · obtain ⟨y,z,ne,xy,xz⟩ := two_vertices_of_cardinal (G.adj x) (E.two x xm).ge
    have keep (v : Fin n) (xv : G.adj x v = true) : v ∉ A ∪ M := by
      have vb := F.right (E.pin x xm v xv)
      exact fun h => (Finset.mem_union.mp h).elim (F.toRule.swap.out vb)
        (fun vm => Finset.disjoint_left.mp dis' vb vm)
    exact ⟨y,z,ne,xy,xz,keep y xy,keep z xz⟩

theorem exactSize : A.card + B.card = G.highCount := by
  rw [← Finset.card_union_of_disjoint F.apart,F.cover,actualHighCard]

theorem enough (C : Core G) (D : Pads G P L) (E : Pads G Q M) (two : 2 ≤ L.card + M.card) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  obtain ⟨_,_,_,left⟩ := F.omissions C D E
  obtain ⟨_,_,_,right⟩ := F.swap.omissions C E D
  have size := F.exactSize
  have tight := C.tight
  omega

end Opt
#print axioms Opt.safe
#print axioms Opt.omissions
#print axioms Opt.enough
end Formal384b.Anchored
