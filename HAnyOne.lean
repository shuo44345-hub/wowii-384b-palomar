module

public import HAnyFrame
public import HAnyZero

@[expose] public section

namespace Formal384b.HubPath
open H12One (AnyFrame)
open H12Two (edgeNe neigh degInsert degErase sizeNeigh)
open H11Rank (degreeOn edgeCount oriented splitHubRank)
variable {n : Nat} {G : Graph n}

/-- The degree floor is on the full H graph; there is no hypothesis
    that each high edge sits in a triangle. -/
structure Core (G : Graph n) where
  H : Finset (Fin n)
  s : Fin n
  hs : s ∈ H
  floor : ∀ v ∈ H.erase s, 3 ≤ degreeOn G H v
  rigid : H12Trim.Rigid G H

def Bare (G : Graph n) (K : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ y ∈ K, G.adj v y = true → ∀ z ∈ K, G.adj v z = true → G.adj y z ≠ true

def Core.Fragile (A : Core G) (v : Fin n) : Prop :=
  v ∈ A.H.erase A.s ∧ G.adj A.s v = true ∧ (degreeOn G A.H v = 3 ∨
    (G.trianglesAt v ≤ 2 ∧ Bare G (A.H.erase A.s) v))

/-- The hub edge at the unique fragile neighbor is the only edge
    on which any triangle support is requested. -/
structure Lone (A : Core G) where
  e : Fin n
  eh : e ∈ A.H.erase A.s
  se : G.adj A.s e = true
  cubic : degreeOn G A.H e = 3
  friend : ∃ a ∈ A.H, G.adj A.s a = true ∧ G.adj e a = true
  single : ∀ v, A.Fragile v → v = e

namespace Lone
variable {A : Core G}

theorem unique (L : Lone A) (v) (vk : v ∈ A.H.erase A.s) (sv : G.adj A.s v = true)
    (cub : degreeOn G A.H v = 3) : v = L.e := L.single v ⟨vk,sv,.inl cub⟩

abbrev K (_ : Lone A) := A.H.erase A.s
abbrev J (L : Lone A) := L.K.erase L.e

theorem back (L : Lone A) (x : Fin n) :
    degreeOn G A.H x = (G.adj x A.s).toNat + degreeOn G L.K x := by
  have h := degInsert G x A.s L.K (Finset.notMem_erase _ _)
  rw [Finset.insert_erase A.hs] at h
  exact h

theorem floor (L : Lone A) (x : Fin n) (xj : x ∈ L.J) : 3 ≤ degreeOn G L.K x := by
  obtain ⟨xe,xk⟩ := Finset.mem_erase.mp xj
  have lo := A.floor x xk
  have eq := L.back x
  cases ed : G.adj x A.s with
  | false =>
    rw [ed] at eq
    change _ = 0 + _ at eq
    omega
  | true =>
    have no : degreeOn G A.H x ≠ 3 :=
      fun h => xe (L.unique x xk ((G.symm A.s x).trans ed) h)
    rw [ed] at eq
    change _ = 1 + _ at eq
    omega

theorem ports (L : Lone A) :
    ∃ a b : Fin n, a ∈ L.J ∧ b ∈ L.J ∧ a ≠ b ∧ G.adj A.s a = true ∧
      G.adj L.e a = true ∧ G.adj L.e b = true ∧ neigh G L.e L.J = {a,b} := by
  obtain ⟨a,ah,sa,ea⟩ := L.friend
  have aj : a ∈ L.J := Finset.mem_erase.mpr ⟨Ne.symm (edgeNe G ea),
    Finset.mem_erase.mpr ⟨Ne.symm (edgeNe G sa),ah⟩⟩
  let N := neigh G L.e L.J
  have an : a ∈ N := Finset.mem_filter.mpr ⟨aj,ea⟩
  have count := L.back L.e
  rw [L.cubic,G.symm L.e A.s,L.se] at count
  change 3 = 1 + degreeOn G L.K L.e at count
  have two : N.card = 2 := by
    change degreeOn G (L.K.erase L.e) L.e = 2
    rw [degErase]
    omega
  have one : (N.erase a).card = 1 := by rw [Finset.card_erase_of_mem an,two]
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (N.erase a).card by omega)
  obtain ⟨ba,bn⟩ := Finset.mem_erase.mp hb
  obtain ⟨bj,eb⟩ := Finset.mem_filter.mp bn
  refine ⟨a,b,aj,bj,Ne.symm ba,sa,ea,eb,?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset an (Finset.singleton_subset_iff.mpr bn)
  · change N.card ≤ _
    simp [two,Ne.symm ba]

theorem offDegree (L : Lone A) (x : Fin n) (no : G.adj x L.e = false) :
    degreeOn G L.J x = degreeOn G L.K x := by
  have eq := degInsert G x L.e L.J (Finset.notMem_erase _ _)
  rw [Finset.insert_erase L.eh,no] at eq
  simpa using eq.symm

/-- An independent off-port neighborhood contributes no internal
    triangles. Remaining triangles use s, but not every neighbor has
    to touch s; this is why the interval version of the cut suffices. -/
theorem independentCount (L : Lone A) (x : Fin n) (xj : x ∈ L.J)
    (no : G.adj x L.e = false)
    (indep : ∀ y ∈ L.J, G.adj x y = true →
      ∀ z ∈ L.J, G.adj x z = true → G.adj y z ≠ true) :
    G.trianglesAt x ≤ degreeOn G L.J x ∧ 3 ≤ G.trianglesAt x := by
  let N := neigh G x L.J
  have xk := (Finset.mem_erase.mp xj).2
  have xh := (Finset.mem_erase.mp xk).2
  have zero : edgeCount G N = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨uj,xu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vj,xv⟩ := Finset.mem_filter.mp hv
    exact if_neg (fun h => indep u uj xu v vj xv h.2)
  have sup : H11Rank.Supported G (insert A.s L.K) x := by
    rw [Finset.insert_erase A.hs]
    exact A.rigid.sup x xh
  have eq : H11Rank.nbr G L.K x = N := by
    have k : insert L.e L.J = L.K := Finset.insert_erase L.eh
    unfold H11Rank.nbr
    conv => lhs; rw [← k,Finset.filter_insert,no]
    simp [N,neigh]
  have rank := splitHubRank G L.K A.s x (Finset.notMem_erase _ _) xk sup
  rw [eq,zero,Nat.zero_add] at rank
  have xs : G.adj x A.s = true := by
    by_contra none
    rw [if_neg none] at rank
    have p := A.rigid.pos x xh
    omega
  rw [if_pos xs] at rank
  have b : Bare G L.K x := by
    have inside (y) (yk : y ∈ L.K) (xy : G.adj x y = true) : y ∈ L.J := by
      refine Finset.mem_erase.mpr ⟨?_,yk⟩
      intro e
      subst y
      rw [no] at xy
      contradiction
    exact fun y yk xy z zk xz => indep y (inside y yk xy) xy z (inside z zk xz) xz
  refine ⟨rank.le.trans (H12Two.degBound G A.s N),?_⟩
  by_contra small
  exact (Finset.mem_erase.mp xj).1
    (L.single x ⟨xk,(G.symm _ _).trans xs,.inr ⟨by omega,b⟩⟩)

theorem toFrame (L : Lone A) :
    ∃ F : AnyFrame G, F.K = L.K ∧ F.e = L.e ∧ G.adj A.s F.a = true := by
  obtain ⟨a,b,aj,bj,ab,sa,ea,eb,shape⟩ := L.ports
  have non (x) (hx : x ∈ L.J) (xa : x ≠ a) (xb : x ≠ b) : G.adj x L.e = false := by
    cases ed : G.adj x L.e with
    | false => rfl
    | true =>
      have h : x ∈ neigh G L.e L.J := Finset.mem_filter.mpr ⟨hx,(G.symm L.e x).trans ed⟩
      simp [shape,xa,xb] at h
  have inj : Set.InjOn G.trianglesAt (↑L.J : Set (Fin n)) := by
    intro x hx y hy eq
    exact A.rigid.inj (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2 eq
  let F : AnyFrame G := ⟨L.K,L.e,a,b,L.eh,aj,bj,ab,ea,eb,L.floor,
    (fun x hx xa xb => (L.floor x hx).trans (L.offDegree x (non x hx xa xb)).symm.le),
    inj,(fun x hx xa xb => L.independentCount x hx (non x hx xa xb))⟩
  exact ⟨F,rfl,rfl,sa⟩

theorem pass (L : Lone A) : Pass G A.H A.s := by
  obtain ⟨F,k,e,sa⟩ := L.toFrame
  obtain ⟨D,sub,sm,hit,paid⟩ := F.solve
  change F.K = A.H.erase A.s at k
  rw [k] at sub sm paid
  refine ⟨D,sub,sm,?_,paid⟩
  rcases hit with h|h
  · exact ⟨F.a,h,sa⟩
  exact ⟨F.e,h,by rw [e]; exact L.se⟩

#print axioms Formal384b.HubPath.Lone.independentCount
#print axioms Formal384b.HubPath.Lone.pass
end Lone

def Cubic (G : Graph n) (H : Finset (Fin n)) (s v : Fin n) :=
  v ∈ H.erase s ∧ G.adj s v = true ∧ degreeOn G H v = 3

theorem Core.zero (A : Core G) (none : ¬ ∃ e, Cubic G A.H A.s e) : Pass G A.H A.s := by
  exact zeroPass G A.H A.s A.hs A.rigid
    (H12ZeroStructure.residualDegree G A.H A.s A.hs A.floor
      (fun e ek se ce => none ⟨e,ek,se,ce⟩))

/-- This version does not require arbitrary high edges to have
    triangle support. It only needs support on actual cubic spokes and
    excludes a second low-rank independent neighborhood at the hub. -/
theorem Core.zeroOrOne (A : Core G)
    (covered : ∀ e, Cubic G A.H A.s e → ∃ a ∈ A.H, G.adj A.s a = true ∧ G.adj e a = true)
    (unique : ∀ e, Cubic G A.H A.s e → ∀ v, A.Fragile v → v = e) :
    Pass G A.H A.s := by
  by_cases first : ∃ e, Cubic G A.H A.s e
  · obtain ⟨e,ce⟩ := first
    let L : Lone A := ⟨e,ce.1,ce.2.1,ce.2.2,covered e ce,unique e ce⟩
    exact L.pass
  exact A.zero first

#print axioms Formal384b.HubPath.Core.zeroOrOne
end Formal384b.HubPath
