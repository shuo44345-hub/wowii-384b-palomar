module

public import H11OneMissDec12

@[expose] public section

/-! At most four nonhub high vertices not paid by the hub.
A closed-incidence double count replaces the separate matching cases.
The entire argument uses the true graph at arbitrary order. -/
namespace Formal384b.H11SinglePendant
open H11Rank

variable {n : Nat} {G : Graph n} {F : Physical G}

def unpaid (F : Physical G) : Finset (Fin n) :=
  F.U.filter (fun x => G.adj x F.s ≠ true)

def touches (G : Graph n) (T : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  T.filter (fun t => t = x ∨ G.adj x t = true)

theorem unpaidIn (F : Physical G) : unpaid F ⊆ F.U := Finset.filter_subset _ _

theorem paidOut (F : Physical G) (x : Fin n) (xu : x ∈ F.U) (xp : x ∉ unpaid F) :
    G.adj x F.s = true := by
  by_contra no
  exact xp (Finset.mem_filter.mpr ⟨xu,no⟩)

theorem touchDegree (G : Graph n) (U : Finset (Fin n)) (x : Fin n) (xu : x ∈ U) :
    (touches G U x).card = degreeOn G U x + 1 := by
  let N := U.filter (fun y => G.adj x y = true)
  have add : touches G U x = insert x N := by
    ext y
    by_cases eq : y = x
    · subst y
      simp [touches,xu]
    · simp [touches,N,eq]
  have out : x ∉ N := by simp [N,G.loopless]
  rw [add,Finset.card_insert_of_notMem out]
  rfl

theorem contactSum (G : Graph n) (U T : Finset (Fin n)) (sub : T ⊆ U) :
    (∑ x ∈ U, (touches G T x).card) = ∑ t ∈ T, (degreeOn G U t + 1) := by
  have row (x : Fin n) : (touches G T x).card =
      ∑ t ∈ T, if t = x ∨ G.adj x t = true then 1 else 0 := Finset.card_filter _ _
  simp only [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← touchDegree G U t (sub ht)]
  unfold touches
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [G.symm x t,eq_comm]

theorem unpaidDegree (F : Physical G) (x : Fin n) (hx : x ∈ unpaid F) :
    degreeOn G (insert F.s F.U) x = degreeOn G F.U x := by
  have no := (Finset.mem_filter.mp hx).2
  simp only [degreeOn,Finset.filter_insert,if_neg no]

theorem unpaidLower (A : Frame F) :
    5 * (unpaid F).card ≤ (∑ x ∈ F.U, (touches G (unpaid F) x).card) + 2 := by
  have sub := unpaidIn F
  have row (x : Fin n) (hx : x ∈ unpaid F) :
      5 ≤ (degreeOn G F.U x + 1) + (if degreeOn G F.U x = 3 then 1 else 0) := by
    have floorX := internalFloor A x (sub hx)
    rw [unpaidDegree F x hx] at floorX
    split <;> omega
  have total := Finset.sum_le_sum row
  rw [constantCount,Finset.sum_add_distrib,weightedCount,← contactSum G F.U _ sub] at total
  obtain ⟨inj,lb,prod⟩ := rankFacts A
  have rare : ((unpaid F).filter (fun x => degreeOn G F.U x = 3)).card ≤ 2 := by
    apply rankCapacity G F.U _ 2 inj lb
    · exact fun _ hx => sub (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨mem,d3⟩ := Finset.mem_filter.mp hx
      have pp := prod x (sub mem)
      rw [unpaidDegree F x mem,d3] at pp
      omega
  omega

theorem missesCount (F : Physical G) (f : Fin n) :
    (missed F f).card + (touches G (unpaid F) f).card = (unpaid F).card := by
  have eq : missed F f = unpaid F \ touches G (unpaid F) f := by
    ext x
    simp only [missed,unpaid,touches,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_erase,
      G.symm f x]
    constructor
    · rintro ⟨⟨xf,xu⟩,none⟩
      exact ⟨⟨xu,fun e => none (Or.inl e)⟩,fun h => h.2.elim xf (fun e => none (Or.inr e))⟩
    · rintro ⟨⟨xu,ns⟩,none⟩
      exact ⟨⟨fun eq => none ⟨⟨xu,ns⟩,Or.inl eq⟩,xu⟩,
        fun h => h.elim ns (fun e => none ⟨⟨xu,ns⟩,Or.inr e⟩)⟩
  have sub : touches G (unpaid F) f ⊆ unpaid F := Finset.filter_subset _ _
  rw [eq,Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]

/-- If no pair covers all but one high point, the total number of
closed contacts with T is at least 5|T|-2 and at most 10(|T|-2).
At |T|=4 a single empty row forces every other row to have size 2. -/
theorem fourTight (A : Frame F) (small : (unpaid F).card ≤ 4)
    (many : ∀ x ∈ F.U, 2 ≤ (missed F x).card) :
    (unpaid F).card = 4 ∧
    ∀ p ∈ F.U, (touches G (unpaid F) p).card = 0 →
      ∀ x ∈ F.U, x ≠ p → (touches G (unpaid F) x).card = 2 := by
  have bound (x : Fin n) (hx : x ∈ F.U) :
      (touches G (unpaid F) x).card + 2 ≤ (unpaid F).card := by
    have eq := missesCount F x
    have lb := many x hx
    omega
  have total := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib,constantCount,constantCount,F.ten] at total
  have lb := unpaidLower A
  have four : (unpaid F).card = 4 := by omega
  refine ⟨four,?_⟩
  intro p hp empty x hx xp
  have row (y : Fin n) (hy : y ∈ F.U.erase p) :
      (touches G (unpaid F) y).card ≤ 2 := by
    have b := bound y (Finset.mem_erase.mp hy).2
    omega
  have mem := Finset.mem_erase.mpr ⟨xp,hx⟩
  have bx := row x mem
  by_contra notTwo
  have strict := Finset.sum_lt_sum row ⟨x,mem,by omega⟩
  have eq := Finset.sum_erase_add F.U (fun y => (touches G (unpaid F) y).card) hp
  rw [constantCount,Finset.card_erase_of_mem hp,F.ten] at strict
  omega

theorem edgeAfterErase (G : Graph n) (T : Finset (Fin n)) (x u : Fin n)
    (out : x ∉ T.erase u) (two : (touches G T x).card = 2) :
    ∃ y ∈ T.erase u, G.adj x y = true := by
  by_contra no
  have sub : touches G T x ⊆ ({u} : Finset (Fin n)) := by
    intro y hy
    obtain ⟨yt,h⟩ := Finset.mem_filter.mp hy
    by_cases eq : y = u
    · exact Finset.mem_singleton.mpr eq
    have keep : y ∈ T.erase u := Finset.mem_erase.mpr ⟨eq,yt⟩
    rcases h with self | edge
    · exact False.elim (out (self ▸ keep))
    · exact False.elim (no ⟨y,keep,edge⟩)
  have cap := Finset.card_le_card sub
  rw [Finset.card_singleton] at cap
  omega

theorem fourRepair (A : Frame F) (four : (unpaid F).card = 4)
    (p : Fin n) (hp : p ∈ F.U) (empty : (touches G (unpaid F) p).card = 0)
    (tight : ∀ x ∈ F.U, x ≠ p → (touches G (unpaid F) x).card = 2) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  have cap := singleDegree G (insert F.s F.U) F.U p
    ⟨F.s,fun y hy _ => Finset.mem_insert.mp hy⟩
  have lb := internalFloor A p hp
  have pos : 0 < degreeOn G F.U p := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
  obtain ⟨vu,pv⟩ := Finset.mem_filter.mp hv
  have avoid (x : Fin n) (touch : x = p ∨ G.adj p x = true) : x ∉ unpaid F := by
    intro xt
    have bad : x ∈ touches G (unpaid F) p := Finset.mem_filter.mpr ⟨xt,touch⟩
    rw [Finset.card_eq_zero.mp empty] at bad
    exact Finset.notMem_empty x bad
  have pp := paidOut F p hp (avoid p (Or.inl rfl))
  have vo := avoid v (Or.inr pv)
  have vt := tight v vu (edgeNe G pv).symm
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (touches G (unpaid F) v).card by omega)
  obtain ⟨ut,hit⟩ := Finset.mem_filter.mp hu
  have uv : G.adj u v = true := by
    rcases hit with eq | e
    · exact False.elim (vo (eq ▸ ut))
    · exact (G.symm u v).trans e
  let R := (unpaid F).erase u
  let K := insert v R
  have rin : R ⊆ unpaid F := Finset.erase_subset _ _
  have voff : v ∉ R := fun h => vo (rin h)
  have vk : v ∈ K := Finset.mem_insert_self _ _
  have rk : R ⊆ K := Finset.subset_insert _ _
  have sub : K ⊆ F.U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq | r
    · exact eq.symm ▸ vu
    · exact unpaidIn F (rin r)
  have size : K.card = 4 := by
    unfold K R
    rw [Finset.card_insert_of_notMem voff,Finset.card_erase_of_mem ut,four]
  apply originalOfFourKeepers F K sub size
  intro x hx om
  by_cases xp : x = p
  · subst x
    exact ⟨F.s,v,fun eq => F.hubOut (eq.symm ▸ vu),pp,pv,Or.inl rfl,Or.inr vk⟩
  have xr : x ∉ R := fun h => om (rk h)
  obtain ⟨y,yr,xy⟩ := edgeAfterErase G (unpaid F) x u xr (tight x hx xp)
  by_cases xt : x ∈ unpaid F
  · have xu : x = u := by
      by_contra ne
      exact xr (Finset.mem_erase.mpr ⟨ne,xt⟩)
    subst x
    exact ⟨v,y,fun eq => voff (eq.symm ▸ yr),uv,xy,Or.inr vk,Or.inr (rk yr)⟩
  · exact ⟨F.s,y,fun eq => F.hubOut (eq.symm ▸ sub (rk yr)),paidOut F x hx xt,
      xy,Or.inl rfl,Or.inr (rk yr)⟩

theorem originalOfAtMostFourUnpaid (A : Frame F) (small : (unpaid F).card ≤ 4) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  by_cases anchor : ∃ f ∈ F.U, (missed F f).card ≤ 1
  · obtain ⟨f,fu,few⟩ := anchor
    exact originalOfAtMostOneMiss A f fu few
  have many (x : Fin n) (hx : x ∈ F.U) : 2 ≤ (missed F x).card := by
    by_contra h
    exact anchor ⟨x,hx,by omega⟩
  obtain ⟨four,tight⟩ := fourTight A small many
  by_cases gap : ∃ p ∈ F.U, (touches G (unpaid F) p).card = 0
  · obtain ⟨p,hp,empty⟩ := gap
    exact fourRepair A four p hp empty (tight p hp empty)
  apply originalOfFourKeepers F (unpaid F) (unpaidIn F) four
  intro x hx om
  have pos : 0 < (touches G (unpaid F) x).card := by
    by_contra h
    exact gap ⟨x,hx,by omega⟩
  obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
  obtain ⟨yt,hit⟩ := Finset.mem_filter.mp hy
  rcases hit with eq | edge
  · exact False.elim (om (eq ▸ yt))
  · exact ⟨F.s,y,fun eq => F.hubOut (eq.symm ▸ unpaidIn F yt),paidOut F x hx om,
      edge,Or.inl rfl,Or.inr yt⟩

theorem nativeAtMostFourUnpaid (P : LoneTipPair G)
    (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (small : (((actualHigh G).erase P.hub).filter
      (fun x => G.adj x P.hub ≠ true)).card ≤ 4) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  obtain ⟨S,ok,seven,gm⟩ := originalOfAtMostFourUnpaid (frameOfLone P q h) small
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms unpaidLower
#print axioms fourTight
#print axioms originalOfAtMostFourUnpaid
#print axioms nativeAtMostFourUnpaid
end Formal384b.H11SinglePendant
