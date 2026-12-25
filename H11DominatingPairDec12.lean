module

public import H11RankSupportDec12
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace H11TwoAnchorCoverage

/-- X singles require a hit; every other target already has both
anchors. Hit includes retaining the vertex itself. -/
def Hits {n : Nat} (adj : Fin n → Fin n → Bool) (x : Fin n)
    (B : Finset (Fin n)) : Prop := x ∈ B ∨ ∃ y ∈ B, adj x y = true

noncomputable def failures {n : Nat} (adj : Fin n → Fin n → Bool)
    (W : Finset (Fin n)) (x : Fin n) : Finset (Finset (Fin n)) := by
  classical
  exact (W.powersetCard 3).filter (fun B => ¬ Hits adj x B)

/-- A sub-84 union bound produces a concrete choice of 3 among 9
simultaneously hitting all genuine closed neighborhoods, not separate
unrelated hits. No distinctness or rank premises are implicit. -/
theorem actualTripleOfBudget {n : Nat} (adj : Fin n → Fin n → Bool)
    (W X : Finset (Fin n)) (nine : W.card = 9)
    (budget : ∑ x ∈ X, (failures adj W x).card < 84) :
    ∃ B ⊆ W, B.card = 3 ∧ ∀ x ∈ X, Hits adj x B := by
  classical
  have pool : (W.powersetCard 3).card = 84 := by
    rw [Finset.card_powersetCard,nine]
    decide
  by_contra no
  have cover : W.powersetCard 3 ⊆ X.biUnion (failures adj W) := by
    intro B hb
    by_contra missed
    have allHits : ∀ x ∈ X, Hits adj x B := by
      intro x hx
      by_contra notHit
      exact missed (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hb,notHit⟩⟩)
    have real := Finset.mem_powersetCard.mp hb
    exact no ⟨B,real.1,real.2,allHits⟩
  have lower := Finset.card_le_card cover
  have upper := Finset.card_biUnion_le (s := X) (t := failures adj W)
  omega

/-- Arithmetic step of the cross-rank paper. m is the number of
single-anchor requests, a the number of k=2, b the number with k<=3,
and c the number with k>=5. If all 9 are requests and no degree is
>=5, the full degree sum is even, since it is a real graph on W. -/
theorem underEightyFour (m a b c bad : Nat)
    (m9 : m ≤ 9) (a2 : a ≤ 2) (b5 : b ≤ 5)
    (rowBound : bad + 3*c ≤ 4*m+6*b+10*a)
    (handshake : m=9 → c=0 → ∃ e : Nat, 2*a+3*(b-a)+4*(m-b)=2*e) :
    bad < 84 := by
  by_cases em : m=9
  · by_cases ec : c=0
    · obtain ⟨e,eq⟩ := handshake em ec
      omega
    · omega
  · omega

/-- Exact count of triples failing the genuine closed neighborhood of
a single-guarded real site x. Count neighbors only inside the actual W. -/
theorem exactSingleRow {n : Nat} (adj : Fin n → Fin n → Bool)
    (W : Finset (Fin n)) (x : Fin n) (inW : x ∈ W) (loop : adj x x = false) :
    (failures adj W x).card =
      (W.card - ((W.filter (fun y => adj x y = true)).card+1)).choose 3 := by
  classical
  let N := W.filter (fun y => adj x y = true)
  let C := insert x N
  have real : failures adj W x = (W \ C).powersetCard 3 := by
    ext B
    constructor
    · intro h
      obtain ⟨pool,avoid⟩ := (Finset.mem_filter.mp h)
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp pool
      refine Finset.mem_powersetCard.mpr ⟨?_,card⟩
      intro y hy
      apply Finset.mem_sdiff.mpr
      refine ⟨sub hy,?_⟩
      intro hc
      rcases Finset.mem_insert.mp hc with eq | hn
      · subst y
        exact avoid (Or.inl hy)
      · exact avoid (Or.inr ⟨y,hy,(Finset.mem_filter.mp hn).2⟩)
    · intro h
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨fun y hy => (Finset.mem_sdiff.mp (sub hy)).1,card⟩,?_⟩
      intro hit
      rcases hit with hself | ⟨y,hy,edge⟩
      · exact (Finset.mem_sdiff.mp (sub hself)).2 (Finset.mem_insert_self x N)
      · obtain ⟨wy,off⟩ := Finset.mem_sdiff.mp (sub hy)
        exact off (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨wy,edge⟩)))
  have cs : C ⊆ W := by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | h
    · simpa only [eq] using inW
    · exact (Finset.mem_filter.mp h).1
  have absent : x ∉ N := by simp [N,loop]
  have cc : C.card = N.card+1 := Finset.card_insert_of_notMem absent
  rw [real,Finset.card_powersetCard,Finset.card_sdiff_of_subset cs,cc]

/-- Row contribution with the correction 3 charged at k>=5. This
finite identity checks all physical residual degrees zero through nine. -/
theorem nineRowCost : ∀ k : Fin 10, 2 ≤ k.val →
    (9-(k.val+1)).choose 3 + (if 5 ≤ k.val then 3 else 0) ≤
      4+(if k.val ≤ 3 then 6 else 0)+(if k.val = 2 then 10 else 0) := by decide

end H11TwoAnchorCoverage

namespace Formal384b.H11SinglePendant

/-- A retained hub, ten other high sites, and the two distinct original
tips. Only edges actually used by the last step are required. -/
structure Physical (G : Graph n) where
  U : Finset (Fin n)
  s : Fin n
  tip : Fin n
  mate : Fin n
  ten : U.card = 10
  hubOut : s ∉ U
  tipOut : tip ∉ U
  mateOut : mate ∉ U
  hubTip : s ≠ tip
  mateTip : mate ≠ tip
  distinctGuards : s ≠ mate
  tipHubEdge : G.adj tip s = true
  tipMateEdge : G.adj tip mate = true

def mark {n : Nat} (A : Finset (Fin n)) : VertexSet n :=
  fun x => decide (x ∈ A)

private theorem nativeCard {n : Nat} (A : Finset (Fin n)) :
    cardinal (mark A) = A.card := by
  let L := (List.finRange n).filter (mark A)
  change L.length = A.card
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  rw [← List.toFinset_card_of_nodup nd]
  have eq : L.toFinset = A := by ext x; simp [L,mark]
  rw [eq]

/-- Four real U keepers and s guard all U omissions. Adjacencies and
guard distinctness refer to the original graph, not a trimmed subgraph. -/
def Guards (G : Graph n) (s : Fin n) (K : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ a b, a ≠ b ∧ G.adj x a = true ∧ G.adj x b = true ∧
    (a = s ∨ a ∈ K) ∧ (b = s ∨ b ∈ K)

theorem originalOfFourKeepers {n : Nat} {G : Graph n} (F : Physical G)
    (K : Finset (Fin n)) (sub : K ⊆ F.U) (four : K.card = 4)
    (guard : ∀ x ∈ F.U, x ∉ K → Guards G F.s K x) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  classical
  let O := insert F.tip (F.U \ K)
  have tipOutside : F.tip ∉ F.U \ K := fun h => F.tipOut (Finset.mem_sdiff.mp h).1
  have size : O.card = 7 := by
    change (insert F.tip (F.U \ K)).card = 7
    rw [Finset.card_insert_of_notMem tipOutside,Finset.card_sdiff_of_subset sub,F.ten,four]
  have out : ∀ y : Fin n, y ≠ F.tip → (y ∉ F.U ∨ y ∈ K) → y ∉ O := by
    intro y yt h hy
    rcases Finset.mem_insert.mp hy with eq | rem
    · exact yt eq
    · obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp rem
      exact h.elim (fun no => no mem) (fun yes => miss yes)
  have hub := out F.s F.hubTip (Or.inl F.hubOut)
  have mate := out F.mate F.mateTip (Or.inl F.mateOut)
  have retained : ∀ y, y = F.s ∨ y ∈ K → y ∉ O := by
    intro y h
    rcases h with rfl | keep
    · exact hub
    · exact out y (fun eq => F.tipOut (eq ▸ sub keep)) (Or.inr keep)
  have ok : Omittable G (mark O) := by
    intro x hx
    have h : x ∈ O := by simpa [mark] using hx
    rcases Finset.mem_insert.mp h with eq | rem
    · subst x
      exact ⟨F.s,F.mate,F.distinctGuards,F.tipHubEdge,F.tipMateEdge,
        by simp [mark,hub],by simp [mark,mate]⟩
    · obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp rem
      obtain ⟨a,b,ab,xa,xb,ha,hb⟩ := guard x mem miss
      exact ⟨a,b,ab,xa,xb,by simp [mark,retained a ha],by simp [mark,retained b hb]⟩
  have sz := (nativeCard O).trans size
  have co := cardinal_complement (mark O)
  have dom := (omittable_complement_iff G (mark O)).mp ok
  have gm := (gammaTwo_spec G).2 (complement (mark O)) dom
  exact ⟨mark O,ok,sz,by omega⟩

/-- The original physical two-anchor terminal, assuming a selected triple
hits each singly guarded vertex's closed neighborhood, never requiring an
unpaid or doubly guarded point to be an edge to itself. -/
theorem originalOfTwoAnchorsHit {n : Nat} {G : Graph n} (F : Physical G)
    (f : Fin n) (inU : f ∈ F.U) (B : Finset (Fin n))
    (bin : B ⊆ F.U) (away : f ∉ B) (three : B.card = 3)
    (dom : ∀ x ∈ F.U, x ≠ f → G.adj x F.s = true ∨ G.adj x f = true)
    (hit : ∀ x ∈ F.U, x ≠ f →
      ¬ (G.adj x F.s = true ∧ G.adj x f = true) →
      x ∈ B ∨ ∃ y ∈ B, G.adj x y = true) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  classical
  let K := insert f B
  have fk : f ∈ K := Finset.mem_insert_self f B
  have bk : B ⊆ K := Finset.subset_insert f B
  have ks : K ⊆ F.U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq | b
    · simpa only [eq] using inU
    · exact bin b
  have four : K.card = 4 := by
    change (insert f B).card = 4
    rw [Finset.card_insert_of_notMem away,three]
  apply originalOfFourKeepers F K ks four
  intro x hx om
  have xf : x ≠ f := fun eq => om (eq.symm ▸ fk)
  have sf : F.s ≠ f := fun eq => F.hubOut (eq.symm ▸ inU)
  by_cases both : G.adj x F.s = true ∧ G.adj x f = true
  · exact ⟨F.s,f,sf,both.1,both.2,Or.inl rfl,Or.inr fk⟩
  · rcases hit x hx xf both with xb | ⟨y,yb,xy⟩
    · exact False.elim (om (bk xb))
    · rcases dom x hx xf with xs | xfa
      · exact ⟨F.s,y,(fun eq => F.hubOut (eq.symm ▸ bin yb)),xs,xy,Or.inl rfl,Or.inr (bk yb)⟩
      · exact ⟨f,y,(fun eq => away (eq.symm ▸ yb)),xfa,xy,Or.inr fk,Or.inr (bk yb)⟩

end Formal384b.H11SinglePendant

namespace Formal384b.H11SinglePendant

open H11Rank H11TwoAnchorCoverage

variable {n : Nat} {G : Graph n}

/-- A frame refers only to the original graph.  In particular no
purported rank list, degree multiset or separate coverage certificate
is a field of this structure. -/
structure Frame (F : Physical G) : Prop where
  q : triangleValueCount G = 13
  low : ∀ y, y ∉ insert F.s F.U → G.degree y ≤ 2
  support : ∀ x ∈ F.U, Supported G (insert F.s F.U) x

theorem rankFacts {F : Physical G} (A : Frame F) :
    Set.InjOn G.trianglesAt (↑F.U : Set (Fin n)) ∧
    (∀ x ∈ F.U, 2 ≤ G.trianglesAt x) ∧
    (∀ x ∈ F.U, 2 * G.trianglesAt x ≤
      degreeOn G (insert F.s F.U) x * (degreeOn G (insert F.s F.U) x - 1)) := by
  have sat : (insert F.s F.U).card + 2 ≤ triangleValueCount G := by
    rw [Finset.card_insert_of_notMem F.hubOut,F.ten,A.q]
  obtain ⟨inj,lb⟩ := separation G _ sat A.low
  have sub := Finset.subset_insert F.s F.U
  exact ⟨fun _ hx _ hy e => inj (sub hx) (sub hy) e,fun x hx => lb x (sub hx),
    fun x hx => degreeProduct G _ x (sub hx) (A.support x hx)⟩

theorem internalFloor {F : Physical G} (A : Frame F) (x : Fin n) (hx : x ∈ F.U) :
    3 ≤ degreeOn G (insert F.s F.U) x := by
  obtain ⟨_,lb,prod⟩ := rankFacts A
  have rank := lb x hx
  have pp := prod x hx
  by_contra small
  have up := Nat.mul_le_mul
    (show degreeOn G (insert F.s F.U) x ≤ 2 by omega)
    (show degreeOn G (insert F.s F.U) x - 1 ≤ 1 by omega)
  omega

/-- This is the actual single-anchor constraint. The anchor may vary
with x. Neither numerical capacity bound is an input. -/
def SingleRows (F : Physical G) (W X : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∃ a, ∀ y ∈ insert F.s F.U, G.adj x y = true → y = a ∨ y ∈ W

theorem requestBounds {F : Physical G} (A : Frame F)
    (W X : Finset (Fin n)) (sub : X ⊆ F.U) (single : SingleRows F W X) :
    (∀ x ∈ X, 2 ≤ degreeOn G W x) ∧
    (X.filter (fun x => degreeOn G W x = 2)).card ≤ 2 ∧
    (X.filter (fun x => degreeOn G W x ≤ 3)).card ≤ 5 := by
  obtain ⟨inj,lb,prod⟩ := rankFacts A
  have extDeg (x : Fin n) (hx : x ∈ X) :=
    singleDegree G (insert F.s F.U) W x (single x hx)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have floorX := internalFloor A x (sub hx)
    have extX := extDeg x hx
    omega
  · apply rankCapacity G F.U (X.filter (fun x => degreeOn G W x = 2)) 2 inj lb (fun x hx => sub (Finset.mem_filter.mp hx).1)
    intro x hx
    obtain ⟨mem,small⟩ := Finset.mem_filter.mp hx
    have b := extDeg x mem
    have up := Nat.mul_le_mul
      (show degreeOn G (insert F.s F.U) x ≤ 3 by omega)
      (show degreeOn G (insert F.s F.U) x - 1 ≤ 2 by omega)
    have pp := prod x (sub mem)
    omega
  · apply rankCapacity G F.U (X.filter (fun x => degreeOn G W x ≤ 3)) 5 inj lb (fun x hx => sub (Finset.mem_filter.mp hx).1)
    intro x hx
    obtain ⟨mem,small⟩ := Finset.mem_filter.mp hx
    have b := extDeg x mem
    have up := Nat.mul_le_mul
      (show degreeOn G (insert F.s F.U) x ≤ 4 by omega)
      (show degreeOn G (insert F.s F.U) x - 1 ≤ 3 by omega)
    have pp := prod x (sub mem)
    omega

theorem weightedCount {α : Type} (X : Finset α) (p : α → Prop)
    [DecidablePred p] (v : Nat) :
    (∑ x ∈ X, if p x then v else 0) = v * (X.filter p).card := by
  rw [← Finset.sum_filter (s := X) p (fun _ => v),Nat.mul_comm]
  exact Finset.sum_const_nat (fun _ _ => rfl)

theorem constantCount {α : Type} (X : Finset α) (v : Nat) :
    (∑ _ ∈ X, v) = v * X.card := by
  rw [Nat.mul_comm]
  exact Finset.sum_const_nat (fun _ _ => rfl)

theorem actualCost (G : Graph n) (W X : Finset (Fin n)) (sub : X ⊆ W)
    (nine : W.card = 9) (floorK : ∀ x ∈ X, 2 ≤ degreeOn G W x) :
    (∑ x ∈ X, (failures G.adj W x).card) +
        3 * (X.filter (fun x => 5 ≤ degreeOn G W x)).card ≤
      4 * X.card + 6 * (X.filter (fun x => degreeOn G W x ≤ 3)).card +
        10 * (X.filter (fun x => degreeOn G W x = 2)).card := by
  have row (x : Fin n) (hx : x ∈ X) :
      (failures G.adj W x).card + (if 5 ≤ degreeOn G W x then 3 else 0) ≤
        4 + (if degreeOn G W x ≤ 3 then 6 else 0) +
          (if degreeOn G W x = 2 then 10 else 0) := by
    have cap : degreeOn G W x ≤ W.card := Finset.card_filter_le _ _
    rw [exactSingleRow G.adj W x (sub hx) (G.loopless x),nine]
    exact nineRowCost ⟨degreeOn G W x,by omega⟩ (floorK x hx)
  have total := Finset.sum_le_sum row
  simpa only [Finset.sum_add_distrib,weightedCount,constantCount] using total

theorem actualParity (G : Graph n) (W X : Finset (Fin n)) (sub : X ⊆ W)
    (nine : W.card = 9) (floorK : ∀ x ∈ X, 2 ≤ degreeOn G W x)
    (full : X.card = 9) (small : (X.filter (fun x => 5 ≤ degreeOn G W x)).card = 0) :
    ∃ e : Nat, 2 * (X.filter (fun x => degreeOn G W x = 2)).card +
      3 * ((X.filter (fun x => degreeOn G W x ≤ 3)).card -
        (X.filter (fun x => degreeOn G W x = 2)).card) +
      4 * (X.card - (X.filter (fun x => degreeOn G W x ≤ 3)).card) = 2 * e := by
  have whole : X = W := Finset.eq_of_subset_of_card_le sub (by omega)
  obtain ⟨e,even⟩ := handshake G W
  have count : (∑ x ∈ X, degreeOn G W x) = 2 * e := by rw [whole,even]
  have row (x : Fin n) (hx : x ∈ X) : degreeOn G W x +
      (if degreeOn G W x = 2 then 1 else 0) +
      (if degreeOn G W x ≤ 3 then 1 else 0) = 4 := by
    have lb := floorK x hx
    have ub : ¬ 5 ≤ degreeOn G W x := by
      intro bad
      have h : x ∈ X.filter (fun t => 5 ≤ degreeOn G W t) :=
        Finset.mem_filter.mpr ⟨hx,bad⟩
      rw [Finset.card_eq_zero.mp small] at h
      exact Finset.notMem_empty x h
    split <;> split <;> omega
  have total : (∑ x ∈ X, (degreeOn G W x +
      (if degreeOn G W x = 2 then 1 else 0) +
      (if degreeOn G W x ≤ 3 then 1 else 0))) = ∑ _ ∈ X, 4 :=
    Finset.sum_congr rfl row
  simp only [Finset.sum_add_distrib,weightedCount,constantCount,count] at total
  have ab : (X.filter (fun x => degreeOn G W x = 2)).card ≤
      (X.filter (fun x => degreeOn G W x ≤ 3)).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem,by omega⟩
  have bm := Finset.card_filter_le X (fun x => degreeOn G W x ≤ 3)
  exact ⟨e,by omega⟩

theorem actualTriple {F : Physical G} (A : Frame F) (W X : Finset (Fin n))
    (inU : W ⊆ F.U) (sub : X ⊆ W) (nine : W.card = 9) (single : SingleRows F W X) :
    ∃ B ⊆ W, B.card = 3 ∧ ∀ x ∈ X, Hits G.adj x B := by
  obtain ⟨floorK,a2,b5⟩ := requestBounds A W X (fun _ hx => inU (sub hx)) single
  have m9 := Finset.card_le_card sub
  apply actualTripleOfBudget G.adj W X nine
  exact underEightyFour X.card _ _ _ _ (by omega) a2 b5
    (actualCost G W X sub nine floorK) (actualParity G W X sub nine floorK)

/-- No budget, parity, degree estimate, rank injection, guards or
chosen triple is assumed. The pair need not be adjacent. -/
theorem originalOfDominatingPair {F : Physical G} (A : Frame F)
    (f : Fin n) (inU : f ∈ F.U)
    (dom : ∀ x ∈ F.U, x ≠ f → G.adj x F.s = true ∨ G.adj x f = true) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  let W := F.U.erase f
  let X := W.filter (fun x => ¬ (G.adj x F.s = true ∧ G.adj x f = true))
  have sub : X ⊆ W := Finset.filter_subset _ _
  have inW : W ⊆ F.U := Finset.erase_subset _ _
  have nine : W.card = 9 := by
    unfold W
    rw [Finset.card_erase_of_mem inU,F.ten]
  have single : SingleRows F W X := by
    intro x hx
    obtain ⟨xw,only⟩ := Finset.mem_filter.mp hx
    obtain ⟨xf,xu⟩ := Finset.mem_erase.mp xw
    rcases dom x xu xf with xs | xfa
    · refine ⟨F.s,?_⟩
      intro y yh edge
      rcases Finset.mem_insert.mp yh with he | yu
      · exact Or.inl he
      · exact Or.inr (Finset.mem_erase.mpr ⟨fun eq => only ⟨xs,eq ▸ edge⟩,yu⟩)
    · refine ⟨f,?_⟩
      intro y yh edge
      rcases Finset.mem_insert.mp yh with he | yu
      · exact False.elim (only ⟨he ▸ edge,xfa⟩)
      · by_cases yf : y = f
        · exact Or.inl yf
        · exact Or.inr (Finset.mem_erase.mpr ⟨yf,yu⟩)
  obtain ⟨B,bw,three,hit⟩ := actualTriple A W X inW sub nine single
  exact originalOfTwoAnchorsHit F f inU B (fun _ h => inW (bw h))
    (fun h => (Finset.mem_erase.mp (bw h)).1 rfl) three dom
    (fun x hx xf one => hit x (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨xf,hx⟩,one⟩))

#print axioms rankFacts
#print axioms requestBounds
#print axioms actualCost
#print axioms actualParity
#print axioms actualTriple
#print axioms originalOfDominatingPair
end Formal384b.H11SinglePendant
