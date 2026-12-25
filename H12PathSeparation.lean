module

public import H12PathArms

@[expose] public section

namespace Formal384b.EdgeSplit
variable {n : Nat} {G : Graph n} {c d : VertexSet n}
  {a b r t u v w x y : Fin n} {S T A B : Finset (Fin n)}

def Floor (G : Graph n) : Prop :=
  ∀ t, 3 ≤ (Finset.univ.filter (fun j => G.adj t j = true)).card

theorem triple (mn : Floor G) (t : Fin n) :
    ∃ x y z, G.adj t x = true ∧ G.adj t y = true ∧ G.adj t z = true ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,y,z,hx,hy,hz,nx,ny,nz⟩ := Finset.two_lt_card_iff.mp (mn t)
  exact ⟨x,y,z,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2,
    (Finset.mem_filter.mp hz).2,nx,ny,nz⟩

theorem twoAway (mn : Floor G) (a t : Fin n) :
    ∃ x y, x ≠ a ∧ y ≠ a ∧ x ≠ y ∧ G.adj t x = true ∧ G.adj t y = true := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := triple mn t
  by_cases xa : x = a
  · subst x; exact ⟨y,z,xy.symm,xz.symm,yz,hy,hz⟩
  by_cases ya : y = a
  · subst y; exact ⟨x,z,xa,yz.symm,xz,hx,hz⟩
  exact ⟨x,y,xa,ya,xy,hx,hy⟩

private theorem samePair (i j k : Bool) : i = j ∨ i = k ∨ j = k := by
  cases i <;> cases j <;> cases k <;> decide

theorem fullArm (mn : Floor G) (p : Walk G r c S t) (sub : S ⊆ A)
    (ne : t ≠ r) (closed : ∀ j, G.adj t j = true → j ∈ S) : Arm G A r (c r) := by
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := triple mn t
  rcases samePair (c x) (c y) (c z) with e|e|e
  · exact armOfPair p sub ne (closed _ hx) (closed _ hy) xy hx hy e
  · exact armOfPair p sub ne (closed _ hx) (closed _ hz) xz hx hz e
  · exact armOfPair p sub ne (closed _ hy) (closed _ hz) yz hy hz e

/-- Endpoints of paths from b that avoid a. -/
def Via (G : Graph n) (a b t : Fin n) : Prop :=
  ∃ S c, Walk G b c S t ∧ a ∉ S ∧ c b = true

theorem Via.more (h : Via G a b t) (edge : G.adj t u = true) (ua : u ≠ a) :
    Via G a b u := by
  obtain ⟨S,c,p,off,cb⟩ := h
  by_cases us : u ∈ S
  · obtain ⟨T,sub,q⟩ := p.toVertex us
    exact ⟨T,c,q,fun h => off (sub h),cb⟩
  obtain ⟨d,q,old,_⟩ := p.extend us edge
  exact ⟨_,d,q,by simp [off,ua.symm],(old _ p.first).trans cb⟩

theorem Via.away (h : Via G a b t) : t ≠ a := by
  obtain ⟨_,_,p,off,_⟩ := h
  exact fun e => off (e ▸ p.last)

/-- When no even cycle through ab has been found, an alternating path
    starting at b cannot end at a second neighbor of a with color true. -/
theorem endpoint (no : ¬ Seed G a b) (ab : G.adj a b = true)
    (p : Walk G b c S t) (off : a ∉ S) (cb : c b = true)
    (ne : t ≠ b) (at' : G.adj a t = true) : c t = false := by
  cases h : c t
  · rfl
  exact False.elim (no (cycleSeed ab p off ne at' cb h))

theorem precolor (no : ¬ Seed G a b) (ab : G.adj a b = true)
    (p : Walk G b c S u) (off : a ∉ S) (cb : c b = true)
    (at' : G.adj a t = true) (fresh : t ∉ S) (ut : G.adj u t = true) : c u = true := by
  obtain ⟨d,q,old,val⟩ := p.extend fresh ut
  have na := distinct at'
  have nb : t ≠ b := fun h => fresh (h.symm ▸ p.first)
  have e := endpoint no ab q (by simp [na,off]) ((old _ p.first).trans cb) nb at'
  rw [val] at e
  cases h : c u <;> simp [h] at e ⊢

theorem awayTriangle (no : ¬ Seed G a b) (ab : G.adj a b = true)
    (ax : G.adj a x = true) (ay : G.adj a y = true) (xy : G.adj x y = true)
    (xb : x ≠ b) (yb : y ≠ b) : ¬ Via G a b x := by
  rintro ⟨S,c,p,off,cb⟩
  by_cases ys : y ∈ S
  · obtain ⟨T,u,ts,q,out,prev⟩ := p.removeLast xb
    obtain ⟨U,ut,w⟩ := q.toVertex (prev _ ys (distinct xy).symm)
    have sep : a ∉ U := fun h => off (ts (ut h))
    have e := precolor no ab w sep cb ax (fun h => out (ut h)) ((G.symm _ _).trans xy)
    rw [endpoint no ab w sep cb yb ay] at e
    contradiction
  have e := precolor no ab p off cb ay ys xy
  rw [endpoint no ab p off cb xb ax] at e
  contradiction

theorem rightArm (mn : Floor G) (no : ¬ Seed G a b) (ab : G.adj a b = true)
    (desc : ∀ i, i ∈ B ↔ Via G a b i) : Arm G B b true := by
  obtain ⟨x,_,xa,_,_,bx,_⟩ := twoAway mn a b
  let U := Finset.univ.erase a
  obtain ⟨S,c,t,sub,p,cb,ne,stop⟩ := longest G U b x true
    (by simp [U,(distinct ab).symm]) (by simp [U,xa]) bx
  have off : a ∉ S := fun h => Finset.notMem_erase _ _ (sub h)
  have sb : S ⊆ B := by
    intro j hj
    obtain ⟨T,ts,q⟩ := p.toVertex hj
    exact (desc j).mpr ⟨T,c,q,fun e => off (ts e),cb⟩
  have present (i) (ia : i ≠ a) (ti : G.adj t i = true) : i ∈ S :=
    stop i (by simp [U,ia]) ti
  rw [←cb]
  by_cases at' : G.adj a t = true
  · obtain ⟨u,v,ua,va,uv,tu,tv⟩ := twoAway mn a t
    have color (i) (inside : i ∈ S) (ti : G.adj t i = true) : c i = true := by
      obtain ⟨T,w,ts,q,out,prev⟩ := p.removeLast ne
      obtain ⟨L,lt,r⟩ := q.toVertex (prev i inside (distinct ti).symm)
      exact precolor no ab r (fun h => off (ts (lt h))) cb at'
        (fun e => out (lt e)) ((G.symm _ _).trans ti)
    have us := present _ ua tu
    have vs := present _ va tv
    exact armOfPair p sb ne us vs uv tu tv ((color _ us tu).trans (color _ vs tv).symm)
  exact fullArm mn p sb ne (fun j tj => present j
    (fun e => at' ((G.symm _ _).trans (e ▸ tj))) tj)

/-- The triangle can lie at the initial point of the left arm; it is
    not required to persist after the removal of a. -/
theorem triangleSeed (mn : Floor G) (ab : G.adj a b = true)
    (ax : G.adj a x = true) (ay : G.adj a y = true) (xy : G.adj x y = true)
    (xb : x ≠ b) (yb : y ≠ b) : Seed G a b := by
  classical
  by_contra no
  let B := Finset.univ.filter (Via G a b)
  let A := Finset.univ.filter (fun i => ¬ Via G a b i)
  have desc (j) : j ∈ B ↔ Via G a b j := by simp [B]
  have left (j) : j ∈ A ↔ ¬ Via G a b j := by simp [A]
  have ha : a ∈ A := (left _).mpr (fun h => h.away rfl)
  have hx : x ∈ A := (left _).mpr (awayTriangle no ab ax ay xy xb yb)
  obtain ⟨S,c,t,sub,p,ca,ne,stop⟩ := longest G A a x false ha hx ax
  have closed (i) (ti : G.adj t i = true) : i ∈ S :=
    stop i ((left _).mpr (fun h =>
      (left _).mp (sub p.last) (h.more ((G.symm _ _).trans ti) ne))) ti
  have l := fullArm mn p sub ne closed
  rw [ca] at l
  exact no (join ab (fun j h => fun h' => (left _).mp h ((desc _).mp h')) l (rightArm mn no ab desc))

#print axioms triangleSeed
end Formal384b.EdgeSplit