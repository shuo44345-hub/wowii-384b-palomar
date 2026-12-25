module

public import H11CycleObstacleDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Cycle
open H11Rank

variable {n : Nat} {G : Graph n}

def bit (G : Graph n) (x y : Fin n) := if G.adj x y = true then 1 else 0

theorem bitRev (G : Graph n) (x y : Fin n) : bit G x y = bit G y x := by
  simp only [bit,G.symm x y]

theorem degreeAdd (G : Graph n) (M : Finset (Fin n)) (z t : Fin n) (out : z ∉ M) :
    degreeOn G (insert z M) t = bit G t z + degreeOn G M t := by
  have off : z ∉ M.filter (fun y => G.adj t y = true) := fun h => out (Finset.mem_filter.mp h).1
  unfold degreeOn bit
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem off]
    omega
  · omega

abbrev near (i j : I) : Prop := i = j ∨ cyclic6 i j

namespace Obstacle
variable (B : Obstacle G)

theorem tested (K : Finset (Fin n)) (sub : K ⊆ B.F.U) (small : K.card ≤ 4)
    (hf : B.f ∉ K → Guards G B.s K B.f)
    (hw : B.w ∉ K → Guards G B.s K B.w)
    (hx : B.x ∉ K → Guards G B.s K B.x)
    (hy : B.y ∉ K → Guards G B.s K B.y)
    (rim : ∀ i, B.v i ∉ K → Guards G B.s K (B.v i)) : False := by
  obtain ⟨L,kl,lu,four⟩ := Finset.exists_subsuperset_card_eq sub small (by rw [B.F.ten]; decide)
  apply B.no
  apply originalOfFourKeepers B.F L lu four
  intro u hu om
  have out : u ∉ K := fun h => om (kl h)
  apply enlargeGuards G _ _ _ _ kl
  rcases B.R.cover u hu with h | h | h | h | h
  · subst u
    exact hf out
  · subst u
    exact hw out
  · subst u
    exact hx out
  · subst u
    exact hy out
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact rim i out

theorem sideTest (k : Fin 2) (z : Fin n) (zu : z ∈ B.F.U) (off : z ∉ B.D.rim)
    (res : ∀ t, t = B.w ∨ t = B.x ∨ t = B.y → t ≠ z →
      2 ≤ (B.mask t ∩ sideMask k.val).card + bit G t z) : False := by
  let K := insert z (B.spots (sideMask k.val))
  have intoK : B.D.side k.val ⊆ K := Finset.subset_insert _ _
  have sub : K ⊆ B.F.U := by
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | mem
    · exact eq.symm ▸ zu
    · exact B.spotIn _ mem
  have away : z ∉ B.spots (sideMask k.val) := fun h => off (B.spotRim _ h)
  have size : K.card ≤ 4 := by
    unfold K
    rw [Finset.card_insert_of_notMem away,B.spotSize,sideCard]
  have get (t : Fin n) (h : t = B.w ∨ t = B.x ∨ t = B.y) (out : t ∉ K) :
      Guards G B.s K t := by
    have diff : t ≠ z := fun e => out (Finset.mem_insert.mpr (Or.inl e))
    have two : 2 ≤ degreeOn G K t := by
      unfold K
      rw [degreeAdd G _ z t away,B.degreeSpots,Nat.add_comm]
      exact res t h diff
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
    obtain ⟨ak,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨bk,eb⟩ := Finset.mem_filter.mp hb
    exact ⟨a,b,ab,ea,eb,Or.inr ak,Or.inr bk⟩
  apply B.tested K sub size
  · exact fun _ => enlargeGuards G _ _ _ _ intoK (B.D.center k.val (by omega))
  · exact get B.w (Or.inl rfl)
  · exact get B.x (Or.inr (Or.inl rfl))
  · exact get B.y (Or.inr (Or.inr rfl))
  · intro i out
    have opp : B.v i ∈ B.D.side (1-k.val) := by
      have ne : i.val % 2 ≠ k.val := fun eq => out (intoK
        (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩,rfl⟩))
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,rfl⟩
    exact enlargeGuards G _ _ _ _ intoK (B.D.pinVertices (1-k.val) k.val (by omega) _ opp)

theorem keepW (k : Fin 2) :
    (B.mask B.x ∩ sideMask k.val).card + bit G B.x B.w ≤ 1 ∨
    (B.mask B.y ∩ sideMask k.val).card + bit G B.y B.w ≤ 1 := by
  by_contra no
  apply B.sideTest k B.w B.R.wu B.R.off
  intro t hit ne
  rcases hit with eq | eq | eq
  · exact False.elim (ne eq)
  · subst t
    by_contra h
    exact no (Or.inl (by omega))
  · subst t
    by_contra h
    exact no (Or.inr (by omega))

theorem keepX (k : Fin 2)
    (guard : 2 ≤ (B.mask B.w ∩ sideMask k.val).card + bit G B.w B.x) :
    (B.mask B.y ∩ sideMask k.val).card + bit G B.y B.x ≤ 1 := by
  by_contra no
  apply B.sideTest k B.x B.R.xu B.notRimX
  intro t hit ne
  rcases hit with eq | eq | eq
  · subst t
    exact guard
  · exact False.elim (ne eq)
  · subst t
    omega

theorem keepY (k : Fin 2)
    (guard : 2 ≤ (B.mask B.w ∩ sideMask k.val).card + bit G B.w B.y) :
    (B.mask B.x ∩ sideMask k.val).card + bit G B.x B.y ≤ 1 := B.flip.keepX k guard

theorem centerGuard (K : Finset (Fin n)) (i : I) (fk : B.f ∈ K)
    (t : Fin n) (ts : t = B.s ∨ t ∈ K) (tf : t ≠ B.f) (e : G.adj (B.v i) t = true) :
    Guards G B.s K (B.v i) :=
  ⟨t,B.f,tf,e,(G.symm _ _).trans (B.D.spoke i),ts,Or.inr fk⟩

theorem badRim (K : Finset (Fin n)) (i : I) (miss : B.v i ∉ K)
    (bad : ¬ Guards G B.s K (B.v i)) (fk : B.f ∈ K) :
    G.adj (B.v i) B.s ≠ true ∧
    (∀ z ∈ K, z ≠ B.f → G.adj (B.v i) z ≠ true) ∧
    (∀ j, B.v j ∈ K → ¬ near i j) := by
  have deny (z : Fin n) (zk : z ∈ K) (zf : z ≠ B.f) (e : G.adj (B.v i) z = true) : False :=
    bad (B.centerGuard K i fk z (Or.inr zk) zf e)
  have sf : B.s ≠ B.f := by
    intro h
    apply B.F.hubOut
    change B.s ∈ B.F.U
    rw [h]
    exact B.fu
  refine ⟨fun e => bad (B.centerGuard K i fk B.s (Or.inl rfl) sf e),deny,?_⟩
  intro j jk nearJ
  rcases nearJ with eq | link
  · exact miss (eq.symm ▸ jk)
  · exact deny _ jk (B.vf j) (B.D.edge i j link)

theorem bareFromTriple (i : I) (wi : G.adj B.w (B.v i) = true ∨
    G.adj B.w B.x = true ∨ G.adj B.w B.y = true) :
    ∃ t : I, t ∉ B.mask B.x ∧ t ∉ B.mask B.y ∧ ¬ near t i ∧
      G.adj (B.v t) B.s ≠ true ∧ G.adj (B.v t) (B.v i) ≠ true := by
  let K : Finset (Fin n) := {B.f,B.x,B.y,B.v i}
  have fk : B.f ∈ K := by simp [K]
  have xk : B.x ∈ K := by simp [K]
  have yk : B.y ∈ K := by simp [K]
  have ik : B.v i ∈ K := by simp [K]
  have sub : K ⊆ B.F.U := by
    intro u hu
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact B.fu
    · exact B.R.xu
    · exact B.R.yu
    · exact B.D.inside i
  have guard : Guards G B.s K B.w := by
    have wf := (G.symm B.w B.f).trans B.R.wf
    rcases wi with h | h | h
    · exact ⟨B.v i,B.f,B.vf i,h,wf,Or.inr ik,Or.inr fk⟩
    · exact ⟨B.x,B.f,B.R.xnf,h,wf,Or.inr xk,Or.inr fk⟩
    · exact ⟨B.y,B.f,B.R.ynf,h,wf,Or.inr yk,Or.inr fk⟩
  by_contra no
  apply B.tested K sub Finset.card_le_four
    (fun h => False.elim (h fk)) (fun _ => guard)
    (fun h => False.elim (h xk)) (fun h => False.elim (h yk))
  intro t out
  by_contra bad
  obtain ⟨ns,deny,far⟩ := B.badRim K t out bad fk
  exact no ⟨t,fun h => deny B.x xk B.R.xnf ((G.symm _ _).trans ((B.memMask _ _).mp h)),
    fun h => deny B.y yk B.R.ynf ((G.symm _ _).trans ((B.memMask _ _).mp h)),
    far i ik,ns,deny (B.v i) ik (B.vf i)⟩

/-- Retain the center, x and two rim points. The y demand is met
either by the two rim points or by x and one of them. -/
theorem bareFromPair (i j : I) (wi : G.adj B.w (B.v i) = true)
    (pay : (G.adj B.x B.y = true ∧ j ∈ B.mask B.y) ∨
      (i ≠ j ∧ i ∈ B.mask B.y ∧ j ∈ B.mask B.y)) :
    ∃ t : I, ¬ near t i ∧ ¬ near t j ∧ t ∉ B.mask B.x ∧
      G.adj (B.v t) B.s ≠ true ∧ G.adj (B.v t) (B.v i) ≠ true ∧
      G.adj (B.v t) (B.v j) ≠ true := by
  let K : Finset (Fin n) := {B.f,B.x,B.v i,B.v j}
  have fk : B.f ∈ K := by simp [K]
  have xk : B.x ∈ K := by simp [K]
  have ik : B.v i ∈ K := by simp [K]
  have jk : B.v j ∈ K := by simp [K]
  have sub : K ⊆ B.F.U := by
    intro u hu
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact B.fu
    · exact B.R.xu
    · exact B.D.inside i
    · exact B.D.inside j
  have gw : Guards G B.s K B.w :=
    ⟨B.v i,B.f,B.vf i,wi,(G.symm _ _).trans B.R.wf,Or.inr ik,Or.inr fk⟩
  have gy : Guards G B.s K B.y := by
    rcases pay with ⟨xy,byj⟩ | ⟨ij,byi,byj⟩
    · exact ⟨B.v j,B.x,B.vx j,(B.memMask _ _).mp byj,(G.symm _ _).trans xy,Or.inr jk,Or.inr xk⟩
    · exact ⟨B.v i,B.v j,fun e => ij (B.D.inj e),
        (B.memMask _ _).mp byi,(B.memMask _ _).mp byj,Or.inr ik,Or.inr jk⟩
  by_contra no
  apply B.tested K sub Finset.card_le_four
    (fun h => False.elim (h fk)) (fun _ => gw)
    (fun h => False.elim (h xk)) (fun _ => gy)
  intro t out
  by_contra bad
  obtain ⟨ns,deny,far⟩ := B.badRim K t out bad fk
  exact no ⟨t,far i ik,far j jk,
    fun h => deny B.x xk B.R.xnf ((G.symm _ _).trans ((B.memMask _ _).mp h)),
    ns,deny (B.v i) ik (B.vf i),deny (B.v j) jk (B.vf j)⟩

#print axioms sideTest
#print axioms bareFromTriple
#print axioms bareFromPair
end Obstacle
end Formal384b.H11SinglePendant.Cycle
