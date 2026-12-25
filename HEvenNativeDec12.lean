module

public import HEvenReserveDec12
public import HEvenRanksDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant
variable {n : Nat}

def Goal (G : Graph n) : Prop :=
  ∃ T : VertexSet n, Omittable G T ∧ cardinal T = (triangleValueCount G + 1)/2 ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2

/-- Every graph with an even number q≥12 of distinct triangle counts
satisfies the exact original inequality, without any restriction on h. -/
theorem nativeEven (G : Graph n) (large : 12 ≤ triangleValueCount G)
    (even : triangleValueCount G % 2 = 0) : Goal G := by
  let m := (triangleValueCount G - 2)/2
  have size : 2*m + 2 = triangleValueCount G := by unfold m; omega
  obtain ⟨U,T,_⟩ := selectPack G m (by omega) ∅ (by rw [Finset.card_empty]; omega)
    (fun _ => True) (fun x _ _ => ⟨x,trivial,rfl⟩)
  obtain ⟨S,ok,sz,_,gm⟩ := nativeEvenSet G U m T.width T.size
    (fun _ hx _ hy => T.inj hx hy) T.low
  exact ⟨S,ok,by omega,by omega⟩

/-- It is enough to lose at most one rank ≥2 when making all neighbors
of a chosen two-valent vertex unavailable for the even set. -/
theorem oddOne (G : Graph n) (large : 13 ≤ triangleValueCount G)
    (odd : triangleValueCount G % 2 = 1) (a : Fin n) (d : G.degree a = 2)
    (k : Nat) (liftRank : ∀ x, G.adj a x = true → 2 ≤ G.trianglesAt x → G.trianglesAt x ≠ k →
      ∃ y, G.adj a y ≠ true ∧ G.trianglesAt y = G.trianglesAt x) : Goal G := by
  let m := (triangleValueCount G - 3)/2
  have size : 2*m + 3 = triangleValueCount G := by unfold m; omega
  have lift (x : Fin n) (hi : 2 ≤ G.trianglesAt x) (out : G.trianglesAt x ∉ ({k} : Finset Nat)) :
      ∃ y, G.adj a y ≠ true ∧ G.trianglesAt y = G.trianglesAt x := by
    by_cases edge : G.adj a x = true
    · exact liftRank x edge hi (fun h => out (Finset.mem_singleton.mpr h))
    · exact ⟨x,edge,rfl⟩
  obtain ⟨U,T,available⟩ := selectPack G m (by omega) {k} (by rw [Finset.card_singleton]; omega)
    (fun y => G.adj a y ≠ true) lift
  have two (x : Fin n) (h : x ∈ ({a} : Nodes n)) : G.degree x = 2 := by
    rw [Finset.mem_singleton.mp h,d]
  have ind (x : Fin n) (h : x ∈ ({a} : Nodes n)) (y : Fin n) (l : y ∈ ({a} : Nodes n)) :
      G.adj x y ≠ true := by simp [Finset.mem_singleton.mp h,Finset.mem_singleton.mp l,G.loopless]
  obtain ⟨S,ok,sz,gm⟩ := addIndependent T {a} two ind (by
    intro x hx y yu
    rw [Finset.mem_singleton.mp hx]
    exact available y yu)
  rw [Finset.card_singleton] at sz gm
  exact ⟨S,ok,by omega,by omega⟩

theorem other (G : Graph n) (a b : Fin n) (d : G.degree a = 2) (ab : G.adj a b = true) :
    ∃ c, G.adj a c = true ∧ b ≠ c ∧ ∀ x, G.adj a x = true → x = b ∨ x = c := by
  have card : (nbr G Finset.univ a).card = 2 := (degreeAll G a).trans d
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp card
  have mem (x : Fin n) : G.adj a x = true ↔ x = u ∨ x = v := by
    have iff : x ∈ nbr G Finset.univ a ↔ G.adj a x = true := by simp [nbr]
    rw [← iff,eq,Finset.mem_insert,Finset.mem_singleton]
  rcases (mem b).mp ab with h | h
  · subst b
    exact ⟨v,(mem v).mpr (Or.inr rfl),ne,fun x => (mem x).mp⟩
  · subst b
    exact ⟨u,(mem u).mpr (Or.inl rfl),ne.symm,fun x e => ((mem x).mp e).symm⟩

theorem nativeOddLowRank (G : Graph n) (large : 13 ≤ triangleValueCount G)
    (odd : triangleValueCount G % 2 = 1) (a b : Fin n) (d : G.degree a = 2)
    (ab : G.adj a b = true) (low : G.trianglesAt b ≤ 1) : Goal G := by
  obtain ⟨c,_,_,allN⟩ := other G a b d ab
  apply oddOne G large odd a d (G.trianglesAt c)
  intro x edge hi notSame
  rcases allN x edge with e | e
  · subst x; omega
  · subst x; exact False.elim (notSame rfl)

theorem nativeOddLowChain (G : Graph n) (large : 13 ≤ triangleValueCount G)
    (odd : triangleValueCount G % 2 = 1) (a b : Fin n) (d : G.degree a = 2)
    (ab : G.adj a b = true) (low : G.degree b ≤ 2) : Goal G :=
  nativeOddLowRank G large odd a b d ab (G.trianglesAt_le_one_of_degree_le_two b low)

theorem nativeOddRepeated (G : Graph n) (large : 13 ≤ triangleValueCount G)
    (odd : triangleValueCount G % 2 = 1) (a b y : Fin n) (d : G.degree a = 2)
    (ab : G.adj a b = true) (same : G.trianglesAt y = G.trianglesAt b)
    (out : G.adj a y ≠ true) : Goal G := by
  obtain ⟨c,_,_,allN⟩ := other G a b d ab
  apply oddOne G large odd a d (G.trianglesAt c)
  intro x edge _ notSame
  rcases allN x edge with e | e
  · subst x; exact ⟨y,out,same⟩
  · subst x; exact False.elim (notSame rfl)

#print axioms nativeEven
#print axioms nativeOddLowRank
#print axioms nativeOddLowChain
#print axioms nativeOddRepeated
end Formal384b.H11Strict.Even
