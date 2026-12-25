module

public import H11J7LargeDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Seven.Counter.Quad
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {B : Counter G}

theorem privateHit (Q : B.Quad) (all : B.Y = B.M) : ∃ v, B.allows v := by
  by_contra fail
  have eq : edgeCount G B.M = edgeCount G B.X := by
    apply silent G _ _ B.xm
    intro v vm vx w wm vw
    exact fail ⟨v,Finset.mem_filter.mpr ⟨vm,w,wm,vw⟩,Or.inr vx,
      Or.inl (by rw [all,Q.four]; decide)⟩
  exact B.edgesNe (by rw [all,eq])

theorem remaining (Q : B.Quad) (r u : Fin n) (rr : r ∈ B.R) (ur : u ∈ B.R)
    (ru : r ≠ u) :
    ∃ w ∈ B.R, w ≠ r ∧ w ≠ u ∧ B.R = {r,u,w} := by
  have inR : u ∈ B.R.erase r := Finset.mem_erase.mpr ⟨ru.symm,ur⟩
  have card : ((B.R.erase r).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem inR,Finset.card_erase_of_mem rr,Q.three]
  obtain ⟨w,eq⟩ := Finset.card_eq_one.mp card
  have we : w ∈ (B.R.erase r).erase u := by rw [eq]; simp
  obtain ⟨wu,wr'⟩ := Finset.mem_erase.mp we
  obtain ⟨wr,inside⟩ := Finset.mem_erase.mp wr'
  refine ⟨w,inside,wr,wu,?_⟩
  rw [← eq,Finset.insert_erase inR,Finset.insert_erase rr]

theorem noSecond (Q : B.Quad) (r u w : Fin n)
    (rr : r ∈ B.R) (ur : u ∈ B.R) (wr : w ∈ B.R) (wu : w ≠ u)
    (ru : G.adj r u = true) : G.adj w r ≠ true := by
  intro edge
  have mem (z : Fin n) (zt : z ∈ B.R) (rz : G.adj r z = true) : z ∈ B.N r ∩ B.R :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨B.rj zt,rz⟩,zt⟩
  exact wu (Finset.card_le_one.mp (Q.sparseR r rr) w (mem w wr ((G.symm _ _).trans edge)) u (mem u ur ru))

theorem otherHits (Q : B.Quad) (x2 : B.X.card = 2)
    (r u w : Fin n) (rl : r ∈ B.low) (ur : u ∈ B.R) (wr : w ∈ B.R)
    (wrn : w ≠ r) (wun : w ≠ u) (cover : B.R = {r,u,w}) (ru : G.adj r u = true) :
    ∃ a ∈ B.X, G.adj w a = true := by
  obtain ⟨rr,two⟩ := Finset.mem_filter.mp rl
  have x3 := (B.smallX x2).2
  have r3 : degreeOn G B.H r = 3 := by rw [B.degreeR _ rr,two]
  have high := (B.twoSlots B.x r w B.xu (B.ju (B.rj rr)) (B.ju (B.rj wr))
    (fun h => B.outX (h.symm ▸ B.rj rr)) (fun h => B.outX (h ▸ B.rj wr)) wrn x3 r3).2
  rw [B.degreeR w wr] at high
  by_contra none
  have sub : B.N w ⊆ B.M \ B.X := by
    intro z hz
    obtain ⟨zj,wz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_sdiff.mpr ⟨?_,fun zx => none ⟨z,zx,wz⟩⟩
    rw [Q.partition] at zj
    rcases Finset.mem_union.mp zj with zr | zm
    · rw [cover] at zr
      simp only [Finset.mem_insert,Finset.mem_singleton] at zr
      rcases zr with rfl | rfl | rfl
      · exact False.elim (Q.noSecond _ _ _ rr ur wr wun ru wz)
      · exact False.elim (Q.noSecond _ _ _ ur rr wr wrn ((G.symm _ _).trans ru) wz)
      · exact False.elim (edgeNe G wz rfl)
    · exact zm
  have cap := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset B.xm,Q.four,x2] at cap
  omega

theorem fourY (Q : B.Quad) (x2 : B.X.card = 2) (y4 : B.Y.card = 4) : False := by
  have all := Finset.eq_of_subset_of_card_le B.ym (show B.M.card ≤ B.Y.card by rw [Q.four,y4])
  obtain ⟨v,hv⟩ := Q.privateHit all
  obtain ⟨r,rl,_,u,ur,ru⟩ := Q.failed v hv
  have rr := (Finset.mem_filter.mp rl).1
  obtain ⟨w,wr,wrn,wun,cover⟩ := Q.remaining r u rr ur (edgeNe G ru)
  obtain ⟨a,ax,wa⟩ := Q.otherHits x2 r u w rl ur wr wrn wun cover ru
  let K : Finset (Fin n) := {B.y,a,r}
  have yk : B.y ∈ K := by simp [K]
  have ak : a ∈ K := by simp [K]
  have rk : r ∈ K := by simp [K]
  have aj := B.nj _ ax
  have rj := B.rj rr
  have sub : K ⊆ B.F.U := by
    intro z hz
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact B.yu
    · exact B.ju aj
    · exact B.ju rj
  have fk : B.f ∉ K := by
    simp [K,B.yf.symm,(edgeNe G (B.hitF _ aj)).symm,(edgeNe G (B.hitF _ rj)).symm]
  have ya : B.y ≠ a := fun h => B.outY (h.symm ▸ aj)
  have good := B.pairSecure K B.x _ _ yk ak ya (B.smallX x2).1 (Finset.mem_filter.mp ax).2
  obtain ⟨t,tj,om,_,none⟩ := B.failure K sub Finset.card_le_three fk good (Or.inl yk)
  rw [Q.partition,← all] at tj
  rcases Finset.mem_union.mp tj with tr | ty
  · rw [cover] at tr
    simp only [Finset.mem_insert,Finset.mem_singleton] at tr
    rcases tr with rfl | rfl | rfl
    · exact om rk
    · exact none _ rk ((G.symm _ _).trans ru)
    · exact none _ ak wa
  · exact none _ yk (B.hitY _ ty)

theorem small (Q : B.Quad) (x2 : B.X.card = 2) : False := by
  have lo := B.biggerY x2
  have hi := Finset.card_le_card B.ym
  rw [Q.four] at hi
  by_cases y3 : B.Y.card = 3
  · exact Q.threeY x2 y3
  · exact Q.fourY x2 (by omega)

theorem eliminate (Q : B.Quad) : False := by
  obtain ⟨a,b,_⟩ := B.sizes
  by_cases x2 : B.X.card = 2
  · exact Q.small x2
  by_cases y2 : B.Y.card = 2
  · exact Q.flip.small y2
  exact Q.bothLarge (by omega) (by omega)

#print axioms otherHits
#print axioms eliminate
end Formal384b.H11SinglePendant.Seven.Counter.Quad
