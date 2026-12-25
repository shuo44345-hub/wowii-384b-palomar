module

public import H12OneFrame
public import H12TwoPhysical

@[expose] public section

namespace Formal384b.H12One
open H12Two (Physical edgeNe neigh degInsert degErase sizeNeigh)
open H11Rank (degreeOn edgeCount oriented splitHubRank)
variable {n : Nat} {G : Graph n}

/-- Exactly one degree-three hub neighbor in the original high graph.
    No port, route, deleted rank or precomputed cut is part of the input. -/
structure Lone (A : Physical G) where
  e : Fin n
  eh : e ∈ A.H.erase A.s
  se : G.adj A.s e = true
  cubic : degreeOn G A.H e = 3
  unique : ∀ v ∈ A.H.erase A.s, G.adj A.s v = true → degreeOn G A.H v = 3 → v = e

namespace Lone
variable {A : Physical G}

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
  obtain ⟨a,ah,sa,ea⟩ := A.edge A.s A.hs L.e (Finset.mem_erase.mp L.eh).2 L.se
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

/-- Off the ports, any supported edge x-y inside J has a third vertex.
    The port deletion excludes e, and independence excludes J, so it
    must be the actual hub. This pins the true rank exactly. -/
theorem independentCount (L : Lone A) (x : Fin n) (xj : x ∈ L.J)
    (no : G.adj x L.e = false)
    (indep : ∀ y ∈ L.J, G.adj x y = true →
      ∀ z ∈ L.J, G.adj x z = true → G.adj y z ≠ true) :
    G.trianglesAt x = degreeOn G L.J x := by
  let N := neigh G x L.J
  have xk := (Finset.mem_erase.mp xj).2
  have xh := (Finset.mem_erase.mp xk).2
  have exits (y : Fin n) (hy : y ∈ N) :
      G.adj x A.s = true ∧ G.adj A.s y = true := by
    obtain ⟨yj,xy⟩ := Finset.mem_filter.mp hy
    have yh := (Finset.mem_erase.mp (Finset.mem_erase.mp yj).2).2
    obtain ⟨z,zh,xz,yz⟩ := A.edge x xh y yh xy
    have zs : z = A.s := by
      by_contra off
      have ze : z ≠ L.e := by
        intro eq
        subst z
        rw [no] at xz
        contradiction
      have zj : z ∈ L.J := Finset.mem_erase.mpr ⟨ze,Finset.mem_erase.mpr ⟨off,zh⟩⟩
      exact indep y yj xy z zj xz yz
    subst z
    exact ⟨xz,(G.symm A.s y).trans yz⟩
  have count : 3 ≤ N.card := by
    change 3 ≤ degreeOn G L.J x
    rw [L.offDegree x no]
    exact L.floor x xj
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
  have xs := (exits y hy).1
  have zero : edgeCount G N = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨uj,xu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vj,xv⟩ := Finset.mem_filter.mp hv
    exact if_neg (fun h => indep u uj xu v vj xv h.2)
  have all : degreeOn G N A.s = N.card :=
    congrArg Finset.card (Finset.filter_eq_self.mpr (fun v hv => (exits v hv).2))
  have sup : H11Rank.Supported G (insert A.s L.K) x := by
    rw [Finset.insert_erase A.hs]
    exact A.sup x xh
  have eq : H11Rank.nbr G L.K x = N := by
    have k : insert L.e L.J = L.K := Finset.insert_erase L.eh
    unfold H11Rank.nbr
    conv => lhs; rw [← k,Finset.filter_insert,no]
    simp [N,neigh]
  have rank := splitHubRank G L.K A.s x (Finset.notMem_erase _ _) xk sup
  rw [eq,zero,if_pos xs,all,Nat.zero_add] at rank
  exact rank

theorem toFrame (L : Lone A) :
    ∃ F : Frame G, F.K = L.K ∧ F.e = L.e ∧ G.adj A.s F.a = true := by
  obtain ⟨a,b,aj,bj,ab,sa,ea,eb,shape⟩ := L.ports
  have non (x) (hx : x ∈ L.J) (xa : x ≠ a) (xb : x ≠ b) : G.adj x L.e = false := by
    cases ed : G.adj x L.e with
    | false => rfl
    | true =>
      have h : x ∈ neigh G L.e L.J := Finset.mem_filter.mpr ⟨hx,(G.symm L.e x).trans ed⟩
      simp [shape,xa,xb] at h
  have inj : Set.InjOn G.trianglesAt (↑L.J : Set (Fin n)) := by
    intro x hx y hy eq
    exact A.inj (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2 eq
  have size : L.K.card = 11 := by rw [Finset.card_erase_of_mem A.hs,A.twelve]
  let F : Frame G := ⟨L.K,L.e,a,b,size,L.eh,aj,bj,ab,ea,eb,L.floor,
    (fun x hx xa xb => (L.floor x hx).trans (L.offDegree x (non x hx xa xb)).symm.le),
    inj,(fun x hx xa xb => L.independentCount x hx (non x hx xa xb))⟩
  exact ⟨F,rfl,rfl,sa⟩

#print axioms Formal384b.H12One.Lone.independentCount
#print axioms Formal384b.H12One.Lone.toFrame
end Lone
end Formal384b.H12One
