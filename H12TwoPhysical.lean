module

public import H12TwoBase
public import H11TrueLinkDec12

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn Supported actualLinkEdges degreeProduct edgeInsert edgeCount twiceEdges fullLink)
variable {n : Nat}

/-- Physical input. The internal triangle supporting each H-edge is
    explicit, not a consequence of the no-low-triangle condition. -/
structure Physical (G : Graph n) where
  H : Finset (Fin n)
  s : Fin n
  hs : s ∈ H
  twelve : H.card = 12
  floor : ∀ v ∈ H.erase s, 3 ≤ degreeOn G H v
  inj : Set.InjOn G.trianglesAt (↑H : Set (Fin n))
  sup : ∀ v ∈ H, Supported G H v
  edge : ∀ u ∈ H, ∀ v ∈ H, G.adj u v = true →
    ∃ w ∈ H, G.adj u w = true ∧ G.adj v w = true

variable {G : Graph n}

theorem edgeNe (G : Graph n) {x y : Fin n} (xy : G.adj x y = true) : x ≠ y := by
  intro h
  subst y
  rw [G.loopless] at xy
  contradiction

theorem Physical.lower (A : Physical G) (x : Fin n) (hx : x ∈ A.H.erase A.s) :
    2 ≤ G.trianglesAt x := by
  let N := neigh G x A.H
  have xh := (Finset.mem_erase.mp hx).2
  have paid : ∀ v ∈ N, 1 ≤ degreeOn G N v := by
    intro v hv
    obtain ⟨vh,xv⟩ := Finset.mem_filter.mp hv
    obtain ⟨w,wh,xw,vw⟩ := A.edge x xh v vh xv
    exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨wh,xw⟩,vw⟩⟩
  have sum := Finset.sum_le_sum paid
  have e : (∑ _ ∈ N, 1) = degreeOn G A.H x := by simp [N,sizeNeigh]
  have c : G.trianglesAt x = edgeCount G N := actualLinkEdges G A.H x xh (A.sup _ xh)
  rw [e,twiceEdges,← c] at sum
  have low := A.floor x hx
  omega

theorem Physical.cubicRank (A : Physical G) (x : Fin n) (hx : x ∈ A.H.erase A.s)
    (cub : degreeOn G A.H x = 3) : G.trianglesAt x = 2 ∨ G.trianglesAt x = 3 := by
  have h := (Finset.mem_erase.mp hx).2
  have high := degreeProduct G A.H x h (A.sup _ h)
  have low := A.lower x hx
  rw [cub] at high
  omega

theorem Physical.triple (A : Physical G) (x a b c : Fin n) (hx : x ∈ A.H)
    (tr : neigh G x A.H = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    G.trianglesAt x = (G.adj b a).toNat + (G.adj b c).toNat + (G.adj c a).toNat := by
  have count : G.trianglesAt x = edgeCount G (neigh G x A.H) :=
    actualLinkEdges G A.H _ hx (A.sup _ hx)
  have aoff : a ∉ ({b,c} : Finset (Fin n)) := by simp [ab,ac]
  have boff : b ∉ ({c} : Finset (Fin n)) := by simp [bc]
  have singleton (z : Fin n) : degreeOn G {c} z = (G.adj z c).toNat := by
    cases h : G.adj z c <;> simp [degreeOn,Finset.filter_singleton,h]
  have atC : edgeCount G {c} = 0 := by simp [edgeCount,H11Rank.oriented]
  rw [count,tr,edgeInsert G _ a aoff,edgeInsert G _ b boff,atC,
    degInsert G a b _ boff,singleton,singleton,G.symm a b,G.symm a c]
  omega

structure Twin (A : Physical G) where
  x : Fin n
  y : Fin n
  xh : x ∈ A.H.erase A.s
  yh : y ∈ A.H.erase A.s
  sx : G.adj A.s x = true
  sy : G.adj A.s y = true
  cx : degreeOn G A.H x = 3
  cy : degreeOn G A.H y = 3
  rx : G.trianglesAt x = 2
  ry : G.trianglesAt y = 3

theorem Physical.orient (A : Physical G) (x y : Fin n)
    (hx : x ∈ A.H.erase A.s) (hy : y ∈ A.H.erase A.s) (ne : x ≠ y)
    (sx : G.adj A.s x = true) (sy : G.adj A.s y = true)
    (cx : degreeOn G A.H x = 3) (cy : degreeOn G A.H y = 3) :
    Nonempty (Twin A) := by
  have dif : G.trianglesAt x ≠ G.trianglesAt y :=
    fun e => ne (A.inj (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 e)
  rcases A.cubicRank x hx cx with two | three
  · exact ⟨⟨x,y,hx,hy,sx,sy,cx,cy,two,(by have k := A.cubicRank y hy cy; omega)⟩⟩
  · exact ⟨⟨y,x,hy,hx,sy,sx,cy,cx,(by have k := A.cubicRank y hy cy; omega),three⟩⟩

variable {A : Physical G}

theorem Twin.ne (T : Twin A) : T.x ≠ T.y := by
  intro h
  have g := congrArg G.trianglesAt h
  rw [T.rx,T.ry] at g
  contradiction

theorem Twin.complete (T : Twin A) :
    ∀ p ∈ neigh G T.y A.H, ∀ q ∈ neigh G T.y A.H, p ≠ q → G.adj p q = true := by
  have h := (Finset.mem_erase.mp T.yh).2
  exact fullLink G _ T.y h (A.sup _ h) (by rw [T.cy,T.ry])

theorem Twin.apart (T : Twin A) : G.adj T.x T.y = false := by
  by_contra wrong
  have xy : G.adj T.x T.y = true := by cases h : G.adj T.x T.y <;> simp_all
  let N := neigh G T.y A.H
  have three : N.card = 3 := T.cy
  have xh := (Finset.mem_erase.mp T.xh).2
  have yh := (Finset.mem_erase.mp T.yh).2
  have xs := (Finset.mem_erase.mp T.xh).1
  have ys := (Finset.mem_erase.mp T.yh).1
  have xN : T.x ∈ N := Finset.mem_filter.mpr ⟨xh,(G.symm T.y T.x).trans xy⟩
  have sN : A.s ∈ N := Finset.mem_filter.mpr ⟨A.hs,(G.symm T.y A.s).trans T.sy⟩
  have x' := Finset.mem_erase.mpr ⟨xs,xN⟩
  have one : ((N.erase A.s).erase T.x).card = 1 := by
    rw [Finset.card_erase_of_mem x',Finset.card_erase_of_mem sN,three]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < ((N.erase A.s).erase T.x).card by omega)
  obtain ⟨ax,mem⟩ := Finset.mem_erase.mp ha
  obtain ⟨as',aN⟩ := Finset.mem_erase.mp mem
  obtain ⟨ah,ya⟩ := Finset.mem_filter.mp aN
  have xa := T.complete T.x xN a aN (Ne.symm ax)
  have es := T.complete a aN A.s sN as'
  have ya' := edgeNe G ya
  have eq : neigh G T.x A.H = {A.s,T.y,a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨A.hs,(G.symm _ _).trans T.sx⟩)
        (Finset.insert_subset (Finset.mem_filter.mpr ⟨yh,xy⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨ah,xa⟩)))
    · rw [sizeNeigh,T.cx]
      simp [Ne.symm ys,Ne.symm as',ya']
  have count := A.triple T.x A.s T.y a xh eq (Ne.symm ys) (Ne.symm as') ya'
  rw [T.rx,G.symm T.y A.s,T.sy,ya,es] at count
  contradiction

#print axioms Formal384b.H12Two.Physical.lower
#print axioms Formal384b.H12Two.Physical.orient
#print axioms Formal384b.H12Two.Twin.apart
end Formal384b.H12Two
