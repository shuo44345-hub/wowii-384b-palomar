module

public import HAnyPaid

@[expose] public section

/- General-order version of the rank-two/rank-three neighboring
   cubic geometry. No cardinality parameter on H. -/
namespace Formal384b.HubFork
open H11Rank (degreeOn actualLinkEdges degreeProduct edgeInsert edgeCount twiceEdges fullLink)
open H12Two (neigh sizeNeigh edgeNe degInsert)
variable {n : Nat}

structure Physical (G : Graph n) extends HubPath.Core G where
  edge : HubPath.Paid G H

variable {G : Graph n}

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
  have c : G.trianglesAt x = edgeCount G N := actualLinkEdges G A.H x xh (A.rigid.sup _ xh)
  rw [e,twiceEdges,← c] at sum
  have low := A.floor x hx
  omega

theorem Physical.cubicRank (A : Physical G) (x : Fin n) (hx : x ∈ A.H.erase A.s)
    (cub : degreeOn G A.H x = 3) : G.trianglesAt x = 2 ∨ G.trianglesAt x = 3 := by
  have h := (Finset.mem_erase.mp hx).2
  have high := degreeProduct G A.H x h (A.rigid.sup _ h)
  have low := A.lower x hx
  rw [cub] at high
  omega

theorem Physical.triple (A : Physical G) (x a b c : Fin n) (hx : x ∈ A.H)
    (tr : neigh G x A.H = {a,b,c}) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    G.trianglesAt x = (G.adj b a).toNat + (G.adj b c).toNat + (G.adj c a).toNat := by
  have count : G.trianglesAt x = edgeCount G (neigh G x A.H) :=
    actualLinkEdges G A.H _ hx (A.rigid.sup _ hx)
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
    fun e => ne (A.rigid.inj (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 e)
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
  exact fullLink G _ T.y h (A.rigid.sup _ h) (by rw [T.cy,T.ry])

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

#print axioms Formal384b.HubFork.Physical.orient
#print axioms Formal384b.HubFork.Twin.apart

namespace Twin
def U (T : Twin A) := ((A.H.erase A.s).erase T.x).erase T.y
def P (T : Twin A) := neigh G T.x T.U
def R (T : Twin A) := neigh G T.y T.U

theorem mem (T : Twin A) (w : Fin n) :
    w ∈ T.U ↔ w ≠ T.y ∧ w ≠ T.x ∧ w ≠ A.s ∧ w ∈ A.H := by
  simp only [U,Finset.mem_erase]

theorem sub (T : Twin A) : T.U ⊆ A.H := fun w h => ((T.mem w).mp h).2.2.2

theorem hubOut (T : Twin A) : A.s ∉ T.U := fun h => ((T.mem _).mp h).2.2.1 rfl
theorem xOut (T : Twin A) : T.x ∉ T.U := fun h => ((T.mem _).mp h).2.1 rfl
theorem yOut (T : Twin A) : T.y ∉ T.U := fun h => ((T.mem _).mp h).1 rfl

theorem cover (T : Twin A) : A.H = insert A.s (insert T.x (insert T.y T.U)) := by
  have ym : T.y ∈ (A.H.erase A.s).erase T.x := Finset.mem_erase.mpr ⟨Ne.symm T.ne,T.yh⟩
  rw [U,Finset.insert_erase ym,Finset.insert_erase T.xh,Finset.insert_erase A.hs]

theorem portsX (T : Twin A) : neigh G T.x A.H = insert A.s T.P := by
  have s := (G.symm T.x A.s).trans T.sx
  have h := T.cover
  unfold neigh
  rw [h]
  simp only [Finset.filter_insert,s,G.loopless,T.apart,if_true,Bool.false_eq_true,if_false]
  rfl

theorem portsY (T : Twin A) : neigh G T.y A.H = insert A.s T.R := by
  have s := (G.symm T.y A.s).trans T.sy
  have e := (G.symm T.y T.x).trans T.apart
  unfold neigh
  rw [T.cover]
  simp only [Finset.filter_insert,s,G.loopless,e,if_true,Bool.false_eq_true,if_false]
  rfl

theorem ps (T : Twin A) : T.P ⊆ T.U := Finset.filter_subset _ _
theorem rs (T : Twin A) : T.R ⊆ T.U := Finset.filter_subset _ _

theorem twoP (T : Twin A) : T.P.card = 2 := by
  have c : (neigh G T.x A.H).card = 3 := T.cx
  have out : A.s ∉ T.P := fun h => T.hubOut (T.ps h)
  rw [T.portsX,Finset.card_insert_of_notMem out] at c
  omega

theorem twoR (T : Twin A) : T.R.card = 2 := by
  have c : (neigh G T.y A.H).card = 3 := T.cy
  have out : A.s ∉ T.R := fun h => T.hubOut (T.rs h)
  rw [T.portsY,Finset.card_insert_of_notMem out] at c
  omega

theorem pCount (T : Twin A) (p : Fin n) (hp : p ∈ T.P) (q : Fin n)
    (hq : q ∈ T.P) (pq : p ≠ q) :
    (G.adj p A.s).toNat + (G.adj p q).toNat + (G.adj q A.s).toNat = 2 := by
  have h : T.P = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    · simp [pq,T.twoP]
  have e : neigh G T.x A.H = {A.s,p,q} := by rw [T.portsX,h]
  have u := (T.mem p).mp (T.ps hp)
  have v := (T.mem q).mp (T.ps hq)
  exact (A.triple T.x A.s p q (Finset.mem_erase.mp T.xh).2 e
    (Ne.symm u.2.2.1) (Ne.symm v.2.2.1) pq).symm.trans T.rx

theorem rEdges (T : Twin A) (p : Fin n) (hp : p ∈ T.R) (q : Fin n)
    (hq : q ∈ T.R) (pq : p ≠ q) : G.adj p A.s = true ∧ G.adj p q = true := by
  have rp : p ∈ neigh G T.y A.H := by rw [T.portsY]; exact Finset.mem_insert_of_mem hp
  have rq : q ∈ neigh G T.y A.H := by rw [T.portsY]; exact Finset.mem_insert_of_mem hq
  have rs : A.s ∈ neigh G T.y A.H := by rw [T.portsY]; exact Finset.mem_insert_self _ _
  exact ⟨T.complete p rp A.s rs ((T.mem p).mp (T.rs hp)).2.2.1,T.complete p rp q rq pq⟩

theorem different (T : Twin A) : T.P ≠ T.R := by
  intro e
  obtain ⟨p,q,pq,eq⟩ := Finset.card_eq_two.mp T.twoP
  have hp : p ∈ T.P := by simp [eq]
  have hq : q ∈ T.P := by simp [eq]
  have rp : p ∈ T.R := e ▸ hp
  have rq : q ∈ T.R := e ▸ hq
  obtain ⟨ps,pq'⟩ := T.rEdges p rp q rq pq
  have qs := (T.rEdges q rq p rp (Ne.symm pq)).1
  have count := T.pCount p hp q hq pq
  rw [ps,pq',qs] at count
  contradiction

theorem big (T : Twin A) (v : Fin n) (vu : v ∈ T.U) : 4 ≤ G.trianglesAt v := by
  obtain ⟨vy,vx,vs,vh⟩ := (T.mem v).mp vu
  have h := A.lower v (Finset.mem_erase.mpr ⟨vs,vh⟩)
  have n2 : G.trianglesAt v ≠ 2 := fun e =>
    vx (A.rigid.inj vh (Finset.mem_erase.mp T.xh).2 (e.trans T.rx.symm))
  have n3 : G.trianglesAt v ≠ 3 := fun e =>
    vy (A.rigid.inj vh (Finset.mem_erase.mp T.yh).2 (e.trans T.ry.symm))
  omega

theorem fourFloor (T : Twin A) (v : Fin n) (vu : v ∈ T.U) :
    4 ≤ degreeOn G A.H v := by
  obtain ⟨_,_,vs,vh⟩ := (T.mem v).mp vu
  have h := Finset.mem_erase.mpr ⟨vs,vh⟩
  have bound := A.floor v h
  have b := T.big v vu
  by_contra small
  have eq : degreeOn G A.H v = 3 := by omega
  have c := A.cubicRank v h eq
  omega

theorem count (T : Twin A) : T.U.card + 3 = A.H.card := by
  have off : T.x ∉ insert T.y T.U := by simp [T.ne,T.xOut]
  have so : A.s ∉ insert T.x (insert T.y T.U) := by
    simp [edgeNe G T.sx,edgeNe G T.sy,T.hubOut]
  have eq := congrArg Finset.card T.cover
  rw [Finset.card_insert_of_notMem so,Finset.card_insert_of_notMem off,
    Finset.card_insert_of_notMem T.yOut] at eq
  omega

theorem degreeEq (T : Twin A) (v : Fin n) :
    degreeOn G A.H v = (G.adj v A.s).toNat + ((G.adj v T.x).toNat +
      ((G.adj v T.y).toNat + degreeOn G T.U v)) := by
  have off : T.x ∉ insert T.y T.U := by simp [T.ne,T.xOut]
  have so : A.s ∉ insert T.x (insert T.y T.U) := by
    simp [edgeNe G T.sx,edgeNe G T.sy,T.hubOut]
  rw [T.cover,degInsert _ _ _ _ so,degInsert _ _ _ _ off,degInsert _ _ _ _ T.yOut]

theorem cross (T : Twin A) (v : Fin n) (vu : v ∈ T.U) :
    G.adj v T.x = true ↔ v ∈ T.P := by simp [P,neigh,vu,G.symm T.x v]

theorem crossR (T : Twin A) (v : Fin n) (vu : v ∈ T.U) :
    G.adj v T.y = true ↔ v ∈ T.R := by simp [R,neigh,vu,G.symm T.y v]

theorem rMark (T : Twin A) (p : Fin n) (hp : p ∈ T.R) : G.adj A.s p = true := by
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp T.twoR
  have choice : ∃ q ∈ T.R, p ≠ q := by
    by_cases pi : p = i
    · exact ⟨j,by simp [e],pi.symm ▸ ij⟩
    exact ⟨i,by simp [e],pi⟩
  obtain ⟨q,hq,pq⟩ := choice
  exact (G.symm _ _).trans (T.rEdges _ hp _ hq pq).1

theorem oneCommon (T : Twin A) (p q : Fin n)
    (pp : p ∈ T.P) (qp : q ∈ T.P) (pr : p ∈ T.R) (qr : q ∈ T.R) : q = p := by
  by_contra ne
  have two := T.pCount q qp p pp ne
  obtain ⟨qs,edge⟩ := T.rEdges q qr p pr ne
  rw [qs,edge,(T.rEdges p pr q qr (Ne.symm ne)).1] at two
  contradiction

theorem selectP (T : Twin A) :
    ∃ p ∈ T.P, G.adj A.s p = true ∧ ∀ q ∈ T.P, q ≠ p → q ∉ T.R := by
  by_cases hit : ∃ p ∈ T.P, p ∈ T.R
  · obtain ⟨p,hp,hr⟩ := hit
    exact ⟨p,hp,T.rMark _ hr,fun q hq ne qr => ne (T.oneCommon p q hp hq hr qr)⟩
  obtain ⟨i,j,ij,e⟩ := Finset.card_eq_two.mp T.twoP
  have ip : i ∈ T.P := by simp [e]
  have jp : j ∈ T.P := by simp [e]
  have out (q) (h : q ∈ T.P) : q ∉ T.R := fun qr => hit ⟨q,h,qr⟩
  by_cases mark : G.adj A.s i = true
  · exact ⟨i,ip,mark,fun q h _ => out q h⟩
  have good : G.adj A.s j = true := by
    have v := T.pCount i ip j jp ij
    rw [G.symm i A.s,G.symm j A.s,Bool.eq_false_iff.mpr mark,Bool.toNat_false] at v
    cases h : G.adj A.s j with
    | true => rfl
    | false =>
      rw [h,Bool.toNat_false] at v
      cases m : G.adj i j <;> simp [m] at v
  exact ⟨j,jp,good,fun q h _ => out q h⟩

#print axioms Formal384b.HubFork.Twin.fourFloor
#print axioms Formal384b.HubFork.Twin.different
#print axioms Formal384b.HubFork.Twin.selectP
end Twin
end Formal384b.HubFork
