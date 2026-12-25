module

public import HEvenCompleteDec12
public import H11LowReserveDec12

@[expose] public section

namespace Formal384b.H11Strict.Even
open H11Rank H11SinglePendant H11Reserve
variable {n : Nat} {G : Graph n} {U : Nodes n}

/-- Any 2m sites, m≥5, of distinct actual triangle ranks at least two
contain m+1 simultaneous omissions. The ambient graph is arbitrary. -/
theorem manyAmongEven {m : Nat} (T : Pack m G U) :
    ∃ O ⊆ U, O.card = m+1 ∧ ∀ x ∈ O, Avoids G O x := by
  have large : ∃ S ⊆ U, m+1 ≤ S.card ∧ ∀ x ∈ S, 2 ≤ off G S x := by
    by_contra no
    have small : Small m G U := by
      intro S su ok
      by_contra many
      exact no ⟨S,su,by omega,ok⟩
    obtain ⟨A,B,C⟩ := build T small
    exact C.impossible
  obtain ⟨S,su,size,safe⟩ := large
  obtain ⟨O,os,many⟩ := Finset.exists_subset_card_eq size
  refine ⟨O,fun _ h => su (os h),many,?_⟩
  intro x xo
  have ok : 1 < (nbr G (Finset.univ \ S) x).card := safe x (os xo)
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp ok
  obtain ⟨us,xu⟩ := Finset.mem_filter.mp hu
  obtain ⟨vs,xv⟩ := Finset.mem_filter.mp hv
  exact ⟨u,v,ne,xu,xv,fun h => (Finset.mem_sdiff.mp us).2 (os h),
    fun h => (Finset.mem_sdiff.mp vs).2 (os h)⟩

theorem nativeEvenSet (G : Graph n) (U : Finset (Fin n)) (m : Nat) (width : 5 ≤ m)
    (size : U.card = 2*m)
    (distinct : ∀ x ∈ U, ∀ y ∈ U, G.trianglesAt x = G.trianglesAt y → x = y)
    (high : ∀ x ∈ U, 2 ≤ G.trianglesAt x) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = m+1 ∧
      (∀ x, S x = true → x ∈ U) ∧ gammaTwo G ≤ n-(m+1) := by
  obtain ⟨O,sub,many,ok⟩ := manyAmongEven (show Pack m G U from
    ⟨width,size,fun x hx y hy => distinct x hx y hy,high⟩)
  have mem (x : Fin n) (hx : mark O x = true) : x ∈ O := by simpa [mark] using hx
  have om : Omittable G (mark O) := by
    intro x hx
    obtain ⟨a,b,ne,xa,xb,ao,bo⟩ := ok x (mem x hx)
    exact ⟨a,b,ne,xa,xb,by simp [mark,ao],by simp [mark,bo]⟩
  have sz := (markedSize O).trans many
  have co := cardinal_complement (mark O)
  have gm := (gammaTwo_spec G).2 _ ((omittable_complement_iff G _).mp om)
  exact ⟨mark O,om,sz,fun x hx => sub (mem x hx),by omega⟩

theorem addIndependent {m : Nat} (T : Pack m G U) (L : Finset (Fin n))
    (two : ∀ t ∈ L, G.degree t = 2)
    (ind : ∀ t ∈ L, ∀ v ∈ L, G.adj t v ≠ true)
    (quiet : ∀ t ∈ L, ∀ v ∈ U, G.adj t v ≠ true) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = L.card + m + 1 ∧
      gammaTwo G ≤ n - (L.card + m + 1) := by
  obtain ⟨O,ou,many,safe⟩ := manyAmongEven T
  have apart : Disjoint L O := by
    apply Finset.disjoint_left.mpr
    intro y yl yo
    have d := T.low y (ou yo)
    have lo := G.trianglesAt_le_one_of_degree_le_two y (two y yl).le
    omega
  have offEdge (t : Fin n) (tl : t ∈ L) (v : Fin n) (vo : v ∈ O) : G.adj t v ≠ true :=
    quiet t tl v (ou vo)
  apply restrictOmit G (L ∪ O) (L.card + m + 1) (by rw [Finset.card_union_of_disjoint apart,many,Nat.add_assoc])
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

/-- Add all selected low vertices to the high omissions. Unlike the
usual reserve estimate this gains an extra omission on the even set. -/
theorem strictReserve (G : Graph n) (sat : G.highCount + 2 ≤ triangleValueCount G)
    (L : Finset (Fin n)) (two : ∀ t ∈ L, G.degree t = 2)
    (ind : ∀ t ∈ L, ∀ v ∈ L, G.adj t v ≠ true)
    (m : Nat) (width : 5 ≤ m)
    (free : (H11Reserve.touches G L).card + 2*m ≤ G.highCount) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = L.card + m + 1 ∧ gammaTwo G ≤ n - (L.card + m + 1) := by
  let H := actualHigh G
  let R := H11Reserve.touches G L
  have sub : R ⊆ H := Finset.filter_subset _ _
  have size : H.card = G.highCount := actualHighCard G
  have enough : 2*m ≤ (H \ R).card := by
    change R.card + 2*m ≤ G.highCount at free
    rw [Finset.card_sdiff_of_subset sub,size]
    omega
  obtain ⟨U,inside,count⟩ := Finset.exists_subset_card_eq enough
  have uh : U ⊆ H := fun _ h => (Finset.mem_sdiff.mp (inside h)).1
  obtain ⟨inj,high⟩ := separation G H (by omega) (by
    intro y hy
    change y ∉ actualHigh G at hy
    rw [memHigh] at hy
    omega)
  have T : Pack m G U := ⟨width,count,fun _ x _ y => inj (uh x) (uh y),fun _ x => high _ (uh x)⟩
  apply addIndependent T L two ind
  intro t tl v vu e
  obtain ⟨vh,no⟩ := Finset.mem_sdiff.mp (inside vu)
  exact no (Finset.mem_filter.mpr ⟨vh,t,tl,e⟩)

#print axioms manyAmongEven
#print axioms nativeEvenSet
#print axioms strictReserve
end Formal384b.H11Strict.Even
