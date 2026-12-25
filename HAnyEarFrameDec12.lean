module

public import HAnyEarCrossDec12

@[expose] public section

namespace Formal384b.FreeEar
open H11SinglePendant (actualHigh actualHighCard memHigh edgeNe)
open H11Rank (nbr degreeOn)
open H11Reserve (Avoids restrictOmit)
open H11Strict (Nodes off degreeAll)
open H11Carry (EarAt)
set_option maxHeartbeats 240000
variable {n : Nat} {G : Graph n} {U A B : Nodes n} {t x y : Fin n}

def Win (G : Graph n) : Prop := gammaTwo G ≤ n - (triangleValueCount G + 1)/2

theorem victory (G : Graph n) (S : Nodes n) (many : triangleValueCount G ≤ 2*S.card)
    (safe : ∀ v ∈ S, Avoids G S v) : Win G := by
  obtain ⟨T,ok,size,_⟩ := restrictOmit G S S.card (Nat.le_refl _) safe
  exact (target_iff_omittable G).mpr ⟨T,ok,by omega⟩

theorem keepTwo (G : Graph n) (D S : Nodes n) (v : Fin n) (dis : ∀ z ∈ D, z ∉ S)
    (two : 2 ≤ degreeOn G D v) : Avoids G S v := by
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp two
  obtain ⟨ad,va⟩ := Finset.mem_filter.mp ha
  obtain ⟨bd,vb⟩ := Finset.mem_filter.mp hb
  exact ⟨a,b,ne,va,vb,dis a ad,dis b bd⟩

structure Frame (G : Graph n) (U : Nodes n) (t x y : Fin n) : Prop where
  ear : EarAt G t x y
  bad : ¬ Win G
  q : triangleValueCount G = G.highCount + 1
  roster : actualHigh G = insert x (insert y U)
  xo : x ∉ U
  yo : y ∉ U
  rank : ∀ v ∈ actualHigh G, 2 ≤ G.trianglesAt v

def Shut (G : Graph n) (A : Nodes n) (t x y : Fin n) : Prop :=
  ∀ z, G.adj x z = true → z = t ∨ z = y ∨ z ∈ A

namespace Frame
variable (F : Frame G U t x y)
include F

theorem xy : x ≠ y := edgeNe G F.ear.2.2.2.2.2
theorem tx : t ≠ x := edgeNe G F.ear.2.2.2.1
theorem ty : t ≠ y := edgeNe G F.ear.2.2.2.2.1

theorem swap : Frame G U t y x := by
  obtain ⟨dt,dx,dy,tx,ty,xy⟩ := F.ear
  exact ⟨⟨dt,dy,dx,ty,tx,(G.symm _ _).trans xy⟩,F.bad,F.q,
    by rw [F.roster,Finset.insert_comm],F.yo,F.xo,F.rank⟩

theorem sub : U ⊆ actualHigh G := by
  rw [F.roster]
  exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)

theorem out : t ∉ U := by
  intro h
  have high := (memHigh G t).mp (F.sub h)
  have low := F.ear.1
  omega

theorem size : triangleValueCount G = U.card + 3 := by
  have xout : x ∉ insert y U := by simp [F.xy,F.xo]
  rw [F.q,← actualHighCard,F.roster,Finset.card_insert_of_notMem xout,
    Finset.card_insert_of_notMem F.yo]

theorem noTip (z : Fin n) (zu : z ∈ U) : G.adj z t ≠ true := by
  intro edge
  rcases F.ear.ends z ((G.symm _ _).trans edge) with rfl|rfl
  · exact F.xo zu
  · exact F.yo zu

/-- Any free omission set can be enlarged by the original ear. -/
theorem short : Short G U := by
  intro S sub safe
  by_contra huge
  have toff : t ∉ S := fun h => F.out (sub h)
  apply F.bad
  apply victory G (insert t S) (by rw [F.size,Finset.card_insert_of_notMem toff]; omega)
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | vs
  · exact ⟨x,y,F.xy,F.ear.2.2.2.1,F.ear.2.2.2.2.1,
      fun h => (Finset.mem_insert.mp h).elim (Ne.symm F.tx) (fun k => F.xo (sub k)),
      fun h => (Finset.mem_insert.mp h).elim (Ne.symm F.ty) (fun k => F.yo (sub k))⟩
  obtain ⟨a,b,ne,va,vb,ao,bo⟩ := keepTwo G (Finset.univ \ S) S v
    (fun _ h => (Finset.mem_sdiff.mp h).2) (safe v vs)
  have nt := F.noTip v (sub vs)
  exact ⟨a,b,ne,va,vb,fun h => (Finset.mem_insert.mp h).elim (fun eq => nt (eq ▸ va)) ao,
    fun h => (Finset.mem_insert.mp h).elim (fun eq => nt (eq ▸ vb)) bo⟩

theorem noDouble (dis : Disjoint A B) (left : Shut G A t x y) (right : Shut G B t x y) :
    False := by
  have sub : nbr G Finset.univ x ⊆ ({t,y} : Nodes n) := by
    intro v hv
    have edge := (Finset.mem_filter.mp hv).2
    rcases left v edge with rfl | rfl | va
    · simp
    · simp
    rcases right v edge with rfl | rfl | vb
    · simp
    · simp
    exact False.elim (Finset.disjoint_left.mp dis va vb)
  have bound := Finset.card_le_card sub
  change degreeOn G Finset.univ x ≤ _ at bound
  rw [degreeAll] at bound
  have hi := F.ear.2.1
  simp [F.ty] at bound
  omega

theorem unlocked (A : Nodes n) (na : t ∉ A) (no : ¬ Shut G A t x y) :
    Avoids G (insert x (insert y A)) x := by
  have h : ∃ z, G.adj x z = true ∧ ¬(z = t ∨ z = y ∨ z ∈ A) := by
    by_contra fail
    exact no (fun z xz => by by_contra out; exact fail ⟨z,xz,out⟩)
  obtain ⟨z,xz,out⟩ := h
  refine ⟨t,z,fun e => out (Or.inl e.symm),(G.symm _ _).trans F.ear.2.2.2.1,xz,
    by simp [F.tx,F.ty,na],?_⟩
  intro mem
  rcases Finset.mem_insert.mp mem with eq | rest
  · exact edgeNe G xz eq.symm
  exact out (Or.inr (Finset.mem_insert.mp rest))

/-- Omitting a whole color and BOTH roots leaves every free vertex
guarded. A root must therefore lack every guard except the ear. -/
theorem shuts (C : Pair G A B) (cover : A ∪ B = U) :
    Shut G A t x y ∨ Shut G A t y x := by
  by_contra no
  have subA : A ⊆ U := by rw [← cover]; exact Finset.subset_union_left
  have subB : B ⊆ U := by rw [← cover]; exact Finset.subset_union_right
  have nt : t ∉ A := fun h => F.out (subA h)
  have nx : x ∉ insert y A := fun h => (Finset.mem_insert.mp h).elim F.xy (fun p => F.xo (subA p))
  have ny : y ∉ A := fun h => F.yo (subA h)
  apply F.bad
  apply victory G (insert x (insert y A))
  · have size := C.size
    rw [cover] at size
    rw [F.size,Finset.card_insert_of_notMem nx,Finset.card_insert_of_notMem ny]
    omega
  intro v hv
  rcases Finset.mem_insert.mp hv with vx | rest
  · subst v
    exact F.unlocked A nt (fun h => no (Or.inl h))
  rcases Finset.mem_insert.mp rest with vy | va
  · subst v
    rw [Finset.insert_comm]
    exact F.swap.unlocked A nt (fun h => no (Or.inr h))
  apply keepTwo G B _ v _ (C.cross_two v va)
  intro z zb mem
  rcases Finset.mem_insert.mp mem with zx|m
  · exact F.xo (zx ▸ subB zb)
  rcases Finset.mem_insert.mp m with zy|za
  · exact F.yo (zy ▸ subB zb)
  exact C.outside za zb

end Frame

#print axioms Frame.short
#print axioms Frame.shuts
#print axioms Frame.noDouble
end Formal384b.FreeEar
