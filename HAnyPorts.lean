module

public import HAnyGeometry
public import HAnyCut

@[expose] public section

namespace Formal384b.HubFork
open H11Rank (degreeOn)
open H12Two (neigh sizeNeigh degInsert)
variable {n : Nat} {G : Graph n} {A : Physical G}

/-- q is the unshared port of the rank-two cubic. If there is a
    shared port at all, it is p=r. -/
structure Names (T : Twin A) where
  p : Fin n
  q : Fin n
  r : Fin n
  t : Fin n
  pp : p ∈ T.P
  qp : q ∈ T.P
  rr : r ∈ T.R
  tr : t ∈ T.R
  pq : p ≠ q
  rt : r ≠ t
  pt : p ≠ t
  out : q ∉ T.R
  mp : G.adj A.s p = true

theorem Twin.names (T : Twin A) : Nonempty (Names T) := by
  obtain ⟨p,pp,mp,off⟩ := T.selectP
  obtain ⟨q,qp,qp'⟩ := another T.P T.twoP.ge p
  obtain ⟨t,tr,tp⟩ := another T.R T.twoR.ge p
  obtain ⟨r,rr,rt⟩ := another T.R T.twoR.ge t
  exact ⟨⟨p,q,r,t,pp,qp,rr,tr,qp'.symm,rt,tp.symm,off q qp qp',mp⟩⟩

namespace Names
variable {T : Twin A} (N : Names T)

theorem split :
    (G.adj A.s N.q = true ∧ G.adj N.p N.q = false) ∨
    (G.adj A.s N.q = false ∧ G.adj N.p N.q = true) := by
  have h := T.pCount N.p N.pp N.q N.qp N.pq
  rw [G.symm N.p A.s,G.symm N.q A.s,N.mp] at h
  cases q : G.adj A.s N.q <;> cases e : G.adj N.p N.q <;> simp [q,e] at h ⊢

theorem pOnly (v : Fin n) (vp : v ∈ T.P) : v = N.p ∨ v = N.q := by
  have eq : ({N.p,N.q} : Finset (Fin n)) = T.P := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset N.pp (Finset.singleton_subset_iff.mpr N.qp)
    rw [T.twoP]
    simp [N.pq]
  rw [← eq] at vp
  exact Finset.mem_insert.mp vp |>.imp_right Finset.mem_singleton.mp

theorem rOnly (v : Fin n) (vr : v ∈ T.R) : v = N.r ∨ v = N.t := by
  have eq : ({N.r,N.t} : Finset (Fin n)) = T.R := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset N.rr (Finset.singleton_subset_iff.mpr N.tr)
    rw [T.twoR]
    simp [N.rt]
  rw [← eq] at vr
  exact Finset.mem_insert.mp vr |>.imp_right Finset.mem_singleton.mp

theorem qr : N.q ≠ N.r := fun e => N.out (e.symm ▸ N.rr)
theorem qt : N.q ≠ N.t := fun e => N.out (e.symm ▸ N.tr)

theorem noX (v) (vu : v ∈ T.U) (vp : v ≠ N.p) (vq : v ≠ N.q) :
    G.adj v T.x = false := Bool.eq_false_iff.mpr
  (fun e => vq ((N.pOnly _ ((T.cross v vu).mp e)).resolve_left vp))

theorem noY (v) (vu : v ∈ T.U) (vr : v ≠ N.r) (vt : v ≠ N.t) :
    G.adj v T.y = false := Bool.eq_false_iff.mpr
  (fun e => vt ((N.rOnly _ ((T.crossR v vu).mp e)).resolve_left vr))

theorem darkOff (v) (vu : v ∈ T.U) (vq : v ≠ N.q) (off : G.adj A.s v = false) :
    G.adj v T.x = false ∧ G.adj v T.y = false := by
  have vp : v ≠ N.p := by
    intro e
    rw [e,N.mp] at off
    contradiction
  refine ⟨N.noX _ vu vp vq,Bool.eq_false_iff.mpr ?_⟩
  intro e
  have lit := T.rMark _ ((T.crossR v vu).mp e)
  rw [off] at lit
  contradiction

theorem high (v) (vu : v ∈ T.U) (vq : v ≠ N.q) (off : G.adj A.s v = false) :
    4 ≤ degreeOn G T.U v := by
  obtain ⟨nx,ny⟩ := N.darkOff v vu vq off
  have lo := T.fourFloor v vu
  rw [T.degreeEq,G.symm v A.s,off,nx,ny] at lo
  simpa using lo

theorem support (v) (vu : v ∈ T.U) (vq : v ≠ N.q) (off : G.adj A.s v = false)
    (u) (uu : u ∈ T.U) (vu' : G.adj v u = true) :
    ∃ w ∈ T.U, G.adj v w = true ∧ G.adj u w = true := by
  obtain ⟨nx,ny⟩ := N.darkOff v vu vq off
  obtain ⟨w,wh,vw,uw⟩ := A.edge v (T.sub vu) u (T.sub uu) vu'
  refine ⟨w,(T.mem w).mpr ⟨?_,?_,?_,wh⟩,vw,uw⟩
  · intro e; rw [e,ny] at vw; contradiction
  · intro e; rw [e,nx] at vw; contradiction
  intro e; rw [e,G.symm,off] at vw; contradiction

theorem erasePaid (v w : Fin n) (vu : v ∈ T.U) (vy : G.adj v T.y = false)
    (no : G.adj A.s v = false ∨ G.adj v w = false) :
    2 ≤ ((neigh G v T.U).erase w).card := by
  have h := T.fourFloor v vu
  rw [T.degreeEq,G.symm v A.s,vy,Bool.toNat_false] at h
  have x1 : (G.adj v T.x).toNat ≤ 1 := by cases G.adj v T.x <;> decide
  have s1 : (G.adj A.s v).toNat ≤ 1 := by cases G.adj A.s v <;> decide
  by_cases hit : w ∈ neigh G v T.U
  · have miss : G.adj A.s v = false :=
      no.resolve_right (fun e => Bool.noConfusion (e.symm.trans (Finset.mem_filter.mp hit).2))
    rw [miss,Bool.toNat_false] at h
    rw [Finset.card_erase_of_mem hit,sizeNeigh]
    omega
  rw [Finset.erase_eq_of_notMem hit,sizeNeigh]
  omega

theorem firstQ : 2 ≤ ((neigh G N.q T.U).erase N.p).card := by
  apply erasePaid N.q N.p (T.ps N.qp) (N.noY _ (T.ps N.qp) N.qr N.qt)
  rcases N.split with h|h
  · exact Or.inr ((G.symm _ _).trans h.2)
  exact Or.inl h.1

theorem firstP (diff : N.p ≠ N.r) (mq : G.adj A.s N.q = true) :
    2 ≤ ((neigh G N.p T.U).erase N.q).card := by
  apply erasePaid N.p N.q (T.ps N.pp) (N.noY _ (T.ps N.pp) diff N.pt)
  rcases N.split with h|h
  · exact Or.inr h.2
  rw [mq] at h
  simp at h

def layout : Layout G where
  W := T.U
  s := A.s
  p := N.p
  q := N.q
  r := N.r
  t := N.t
  pw := T.ps N.pp
  qw := T.ps N.qp
  rw := T.rs N.rr
  tw := T.rs N.tr
  pq := N.pq
  pt := N.pt
  qr := N.qr
  qt := N.qt
  rt := N.rt
  mp := N.mp
  mr := T.rMark _ N.rr
  mt := T.rMark _ N.tr
  edge := (T.rEdges _ N.rr _ N.tr N.rt).2
  split := N.split
  firstQ := N.firstQ
  firstP := N.firstP
  high := N.high
  support := N.support

theorem intake : Intake N.layout A.H T.x T.y := by
  refine ⟨T.hubOut,T.cover,T.count,T.sx,T.sy,(Finset.mem_filter.mp N.pp).2,
    (Finset.mem_filter.mp N.qp).2,(Finset.mem_filter.mp N.rr).2,(Finset.mem_filter.mp N.tr).2,?_⟩
  intro v vu vp vq vr vt
  have high := T.fourFloor v vu
  rw [T.degreeEq,N.noX v vu vp vq,N.noY v vu vr vt,Bool.toNat_false] at high
  change 3 ≤ degreeOn G (insert A.s T.U) v
  rw [degInsert _ _ _ _ T.hubOut]
  omega

#print axioms Formal384b.HubFork.Names.intake
end Names
end Formal384b.HubFork
