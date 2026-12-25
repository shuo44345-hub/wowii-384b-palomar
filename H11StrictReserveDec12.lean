module

public import H11StrictFinalDec12
public import H11LowReserveDec12

@[expose] public section

namespace Formal384b.H11Strict
open H11Rank H11SinglePendant H11Reserve
variable {n : Nat} {G : Graph n} {U : Nodes n}

/-- Any ten sites of distinct actual triangle ranks at least two
contain six simultaneous omissions. The ambient graph is arbitrary. -/
theorem sixAmongTen (T : Ten G U) :
    ∃ O ⊆ U, O.card = 6 ∧ ∀ x ∈ O, Avoids G O x := by
  have large : ∃ S ⊆ U, 6 ≤ S.card ∧ ∀ x ∈ S, 2 ≤ off G S x := by
    by_contra no
    have small : Small G U := by
      intro S su ok
      by_contra many
      exact no ⟨S,su,by omega,ok⟩
    obtain ⟨A,B,C⟩ := build T small
    exact C.impossible
  obtain ⟨S,su,size,safe⟩ := large
  obtain ⟨O,os,six⟩ := Finset.exists_subset_card_eq size
  refine ⟨O,fun _ h => su (os h),six,?_⟩
  intro x xo
  have ok : 1 < (nbr G (Finset.univ \ S) x).card := safe x (os xo)
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp ok
  obtain ⟨us,xu⟩ := Finset.mem_filter.mp hu
  obtain ⟨vs,xv⟩ := Finset.mem_filter.mp hv
  exact ⟨u,v,ne,xu,xv,fun h => (Finset.mem_sdiff.mp us).2 (os h),
    fun h => (Finset.mem_sdiff.mp vs).2 (os h)⟩

theorem nativeSixAmongTen (G : Graph n) (U : Finset (Fin n)) (size : U.card = 10)
    (distinct : ∀ x ∈ U, ∀ y ∈ U, G.trianglesAt x = G.trianglesAt y → x = y)
    (high : ∀ x ∈ U, 2 ≤ G.trianglesAt x) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 6 ∧
      (∀ x, S x = true → x ∈ U) ∧ gammaTwo G ≤ n-6 := by
  obtain ⟨O,sub,six,ok⟩ := sixAmongTen (show Ten G U from
    ⟨size,fun x hx y hy => distinct x hx y hy,high⟩)
  have mem (x : Fin n) (hx : mark O x = true) : x ∈ O := by simpa [mark] using hx
  have om : Omittable G (mark O) := by
    intro x hx
    obtain ⟨a,b,ne,xa,xb,ao,bo⟩ := ok x (mem x hx)
    exact ⟨a,b,ne,xa,xb,by simp [mark,ao],by simp [mark,bo]⟩
  have sz := (markedSize O).trans six
  have co := cardinal_complement (mark O)
  have gm := (gammaTwo_spec G).2 _ ((omittable_complement_iff G _).mp om)
  exact ⟨mark O,om,sz,fun x hx => sub (mem x hx),by omega⟩

/-- Add all selected low vertices to the six omissions. Unlike the
usual reserve estimate this gains an extra omission on ten high sites. -/
theorem strictReserve (G : Graph n) (sat : G.highCount + 2 ≤ triangleValueCount G)
    (L : Finset (Fin n)) (two : ∀ t ∈ L, G.degree t = 2)
    (ind : ∀ t ∈ L, ∀ v ∈ L, G.adj t v ≠ true)
    (free : (H11Reserve.touches G L).card + 10 ≤ G.highCount) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = L.card + 6 ∧ gammaTwo G ≤ n - (L.card + 6) := by
  let H := actualHigh G
  let R := H11Reserve.touches G L
  have sub : R ⊆ H := Finset.filter_subset _ _
  have size : H.card = G.highCount := actualHighCard G
  have enough : 10 ≤ (H \ R).card := by
    change R.card + 10 ≤ G.highCount at free
    rw [Finset.card_sdiff_of_subset sub,size]
    omega
  obtain ⟨U,inside,ten⟩ := Finset.exists_subset_card_eq enough
  have uh : U ⊆ H := fun _ h => (Finset.mem_sdiff.mp (inside h)).1
  obtain ⟨inj,high⟩ := separation G H (by omega) (by
    intro y hy
    change y ∉ actualHigh G at hy
    rw [memHigh] at hy
    omega)
  have T : Ten G U := ⟨ten,fun _ x _ y => inj (uh x) (uh y),fun _ x => high _ (uh x)⟩
  obtain ⟨O,ou,six,safe⟩ := sixAmongTen T
  have apart : Disjoint L O := by
    apply Finset.disjoint_left.mpr
    intro y yl yo
    have d := (memHigh G y).mp (uh (ou yo))
    have lo := two y yl
    omega
  have offEdge (t : Fin n) (tl : t ∈ L) (v : Fin n) (vo : v ∈ O) : G.adj t v ≠ true := by
    intro e
    obtain ⟨vh,no⟩ := Finset.mem_sdiff.mp (inside (ou vo))
    exact no (Finset.mem_filter.mpr ⟨vh,t,tl,e⟩)
  apply restrictOmit G (L ∪ O) (L.card + 6) (by rw [Finset.card_union_of_disjoint apart,six])
  intro t ht
  rcases Finset.mem_union.mp ht with l | o
  · obtain ⟨u,v,ne,tu,tv⟩ := two_vertices_of_cardinal (G.adj t) (two t l).ge
    have keep (w : Fin n) (tw : G.adj t w = true) : w ∉ L ∪ O := fun h =>
      (Finset.mem_union.mp h).elim (fun wl => ind t l w wl tw) (fun wo => offEdge t l w wo tw)
    exact ⟨u,v,ne,tu,tv,keep u tu,keep v tv⟩
  · obtain ⟨u,v,ne,tu,tv,uo,vo⟩ := safe t o
    have keep (w : Fin n) (tw : G.adj t w = true) (wo : w ∉ O) : w ∉ L ∪ O := fun h =>
      (Finset.mem_union.mp h).elim (fun wl => offEdge w wl t o ((G.symm _ _).trans tw)) wo
    exact ⟨u,v,ne,tu,tv,keep u tu uo,keep v tv vo⟩

#print axioms sixAmongTen
#print axioms nativeSixAmongTen
#print axioms strictReserve
end Formal384b.H11Strict
