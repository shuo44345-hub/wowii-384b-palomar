module

public import HAnyRegions

@[expose] public section

namespace Formal384b.HubFork
variable {n : Nat} {G : Graph n} {U V : Finset (Fin n)} {a b i j r t : Fin n} {k : Bool}

theorem fullPair (X : Finset (Fin n)) (two : 2 ≤ X.card) (r t : Fin n)
    (only : ¬ ∃ x ∈ X, x ≠ r ∧ x ≠ t) : X = {r,t} := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    by_cases xr : x = r
    · exact Finset.mem_insert.mpr (Or.inl xr)
    have xt : x = t := by
      by_contra ne
      exact only ⟨x,hx,xr,ne⟩
    simp [xt]
  exact (Finset.card_insert_le r {t}).trans (by simpa using two)

/-- There is an admissible pair of exits. If the two menus are both
    exactly {r,t}, choose the same exit for equal color demands, or
    different exits for different demands. -/
theorem align (X Y : Finset (Fin n)) (left : 2 ≤ X.card) (right : 2 ≤ Y.card)
    (r t : Fin n) (rt : r ≠ t) (f g : Bool) :
    ∃ x ∈ X, ∃ y ∈ Y, (x = y → f = g) ∧
      (x = r → y = t → f ≠ g) ∧ (x = t → y = r → f ≠ g) := by
  by_cases u : ∃ x ∈ X, x ≠ r ∧ x ≠ t
  · obtain ⟨x,hx,xr,xt⟩ := u
    obtain ⟨y,hy,yx⟩ := another Y right x
    exact ⟨x,hx,y,hy,fun e => False.elim (yx e.symm),
      fun e => False.elim (xr e),fun e => False.elim (xt e)⟩
  by_cases v : ∃ y ∈ Y, y ≠ r ∧ y ≠ t
  · obtain ⟨y,hy,yr,yt⟩ := v
    obtain ⟨x,hx,xy⟩ := another X left y
    exact ⟨x,hx,y,hy,fun e => False.elim (xy e),
      fun _ e => False.elim (yt e),fun _ e => False.elim (yr e)⟩
  have eqX := fullPair X left r t u
  have eqY := fullPair Y right r t v
  by_cases same : f = g
  · exact ⟨r,by simp [eqX],r,by simp [eqY],fun _ => same,
      fun _ e => False.elim (rt e),fun e => False.elim (rt e)⟩
  exact ⟨r,by simp [eqX],t,by simp [eqY],fun e => False.elim (rt e),
    fun _ _ => same,fun _ _ => same⟩

namespace Layout
variable (L : Layout G)

theorem apart (diff : L.p ≠ L.r) (mark : G.adj L.s L.q = true) (no : ¬ L.Joined) :
    L.Partial := by
  obtain ⟨U,V,ub,vb,sep,⟨X,xb,xx,f,left⟩,⟨Y,yb,yy,g,right⟩⟩ := L.regions diff mark no
  obtain ⟨x,hx,y,hy,same,rt,tr⟩ := align X Y xx yy L.r L.t L.rt f g
  obtain ⟨A,ax,af⟩ := left x hx
  obtain ⟨B,by',bg⟩ := right y hy
  obtain ⟨xw,xo⟩ := Finset.mem_sdiff.mp (xb hx)
  obtain ⟨yw,yo⟩ := Finset.mem_sdiff.mp (yb hy)
  have aw := ax.trans (Finset.insert_subset xw (ub.trans L.bandSub))
  have bw := by'.trans (Finset.insert_subset yw (vb.trans L.bandSub))
  have xa (i) (ia : i ∈ A.S) (out : i ∉ L.band) : i = x :=
    (Finset.mem_insert.mp (ax ia)).resolve_right (fun iu => out (ub iu))
  have yb' (i) (ib : i ∈ B.S) (out : i ∉ L.band) : i = y :=
    (Finset.mem_insert.mp (by' ib)).resolve_right (fun iv => out (vb iv))
  have agree (i) (ia : i ∈ A.S) (ib : i ∈ B.S) : A.c i = B.c i := by
    have out : i ∉ L.band := by
      intro h
      have iu := (Finset.mem_insert.mp (ax ia)).resolve_left (fun e => xo (e ▸ h))
      have iv := (Finset.mem_insert.mp (by' ib)).resolve_left (fun e => yo (e ▸ h))
      exact sep i iu iv
    have ix := xa i ia out
    have iy := yb' i ib out
    have ai : A.c i = f := by rw [ix]; exact af (ix ▸ ia)
    have bi : B.c i = g := by rw [iy]; exact bg (iy ▸ ib)
    exact ai.trans ((same (ix.symm.trans iy)).trans bi.symm)
  let d : VertexSet n := fun i => if i ∈ A.S then A.c i else B.c i
  have da (i) (ia : i ∈ A.S) : d i = A.c i := by simp [d,ia]
  have db (i) (ib : i ∈ B.S) : d i = B.c i := by
    by_cases ia : i ∈ A.S
    · exact (da i ia).trans (agree _ ia ib)
    simp [d,ia]
  have l : A.S ⊆ A.S ∪ B.S := Finset.subset_union_left
  have r : B.S ⊆ A.S ∪ B.S := Finset.subset_union_right
  refine ⟨A.S ∪ B.S,Finset.union_subset aw bw,d,l A.root,r B.root,
    (da _ A.root).trans A.color,(db _ B.root).trans B.color,?_,?_⟩
  · intro hr ht
    have ro := L.rOff diff
    have to' := L.tOff
    have va (i) (ia : i ∈ A.S) (out : i ∉ L.band) : d i = f := by
      have e := xa i ia out
      rw [da i ia,e]
      exact af (e ▸ ia)
    have vb' (i) (ib : i ∈ B.S) (out : i ∉ L.band) : d i = g := by
      have e := yb' i ib out
      rw [db i ib,e]
      exact bg (e ▸ ib)
    rcases Finset.mem_union.mp hr with ra|rb <;> rcases Finset.mem_union.mp ht with ta|tb
    · exact False.elim (L.rt ((xa _ ra ro).trans (xa _ ta to').symm))
    · rw [va _ ra ro,vb' _ tb to']
      exact rt (xa _ ra ro).symm (yb' _ tb to').symm
    · rw [vb' _ rb ro,va _ ta to']
      exact Ne.symm (tr (xa _ ta to').symm (yb' _ rb ro).symm)
    exact False.elim (L.rt ((yb' _ rb ro).trans (yb' _ tb to').symm))
  intro i hi _ _
  rcases Finset.mem_union.mp hi with ia|ib
  · exact (A.all L.mp _ ia).change ia l da
  exact (B.all mark _ ib).change ib r db

theorem pin : L.Pinned := by
  apply L.orient
  by_cases hit : L.p = L.r
  · exact L.single (Or.inl hit)
  rcases L.split with ⟨mark,no⟩|⟨_,edge⟩
  · by_cases meet : L.Joined
    · exact L.meet hit mark no meet
    exact L.apart hit mark meet
  exact L.single (Or.inr edge)

#print axioms Formal384b.HubFork.align
#print axioms Formal384b.HubFork.Layout.pin
end Layout
end Formal384b.HubFork
