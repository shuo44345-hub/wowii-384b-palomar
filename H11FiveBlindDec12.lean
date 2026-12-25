module

public import H11FiveTwinsDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Five
open H11Rank
variable {n : Nat} {G : Graph n}
open Cycle
namespace Case
variable (B : Case G)

theorem left : (B.D = 8 ∨ B.D = 10) ∧ 1 ≤ B.Z.card ∧ B.Z.card ≤ 2 ∧
    2 * B.S.card + B.E.card ≤ 3 := by
  have bd := B.budget.1
  have z := B.blind
  obtain ⟨_,c,_⟩ := B.charges
  obtain ⟨_,hi,e,eq⟩ := B.counts
  omega

theorem eight (d : B.D = 8) : B.Z.card = 1 ∧ B.S.card = 0 ∧ B.E.card ≤ 1 ∧
    3 ≤ B.M.card ∧ (B.E.card ≠ 0 → B.rare.card = 2) := by
  obtain ⟨bd,tight⟩ := B.budget
  have z := B.blind
  obtain ⟨t,c,_⟩ := B.charges
  have span := B.counts.1
  omega

theorem zfloor (p : Fin n) (pz : p ∈ B.Z) : 2 ≤ B.a p := by
  obtain ⟨pp,d⟩ := Finset.mem_filter.mp pz
  have f := B.pfloor p pp
  have eq := B.parts p
  omega

theorem efloor (p : Fin n) (pe : p ∈ B.E) : 1 ≤ B.a p := by
  obtain ⟨pp,d⟩ := Finset.mem_filter.mp pe
  by_contra low
  have zero : (nbr G B.P p).card = 0 := show B.a p = 0 by omega
  have sub : nbr G (nbr G B.U p) B.F.s ⊆ nbr G B.P p := by
    intro z hz
    obtain ⟨zp,sz⟩ := Finset.mem_filter.mp hz
    obtain ⟨zu,pz⟩ := Finset.mem_filter.mp zp
    exact Finset.mem_filter.mpr ⟨(paidIff B.F z zu).mpr ((G.symm _ _).trans sz),pz⟩
  have cap := Finset.card_le_card sub
  rw [zero] at cap
  have bonus : degreeOn G (nbr G B.U p) B.F.s = 0 := Nat.eq_zero_of_le_zero cap
  have eq := B.parts p
  have sz : (nbr G B.U p).card = 2 := show B.h p = 2 by omega
  have lower := (rankFacts B.A).2.1 p (B.pu pp)
  rw [splitHubRank G B.U B.F.s p B.F.hubOut (B.pu pp) (B.A.support p (B.pu pp)),
    if_pos (B.adj pp),bonus, Nat.add_zero] at lower
  have bound := edgeBound G (nbr G B.U p)
  rw [sz] at bound
  omega

theorem zlarge (p : Fin n) (pz : p ∈ B.Z) (tight : B.rare.card = 2) : 3 ≤ B.a p := by
  obtain ⟨pp,d⟩ := Finset.mem_filter.mp pz
  have off : p ∉ B.rare := fun h => B.pt pp (Finset.mem_filter.mp h).1
  by_contra low
  have eq := B.parts p
  obtain ⟨inj,lb,prod⟩ := rankFacts B.A
  have cap : (insert p B.rare).card ≤ 2 := by
    apply rankCapacity G B.U _ 2 inj lb
    · exact Finset.insert_subset (B.pu pp) (fun _ h => B.tu (Finset.mem_filter.mp h).1)
    intro x hx
    rcases Finset.mem_insert.mp hx with e|r
    · subst x
      have s := prod p (B.pu pp)
      rw [degreeAdd G _ _ _ B.F.hubOut,bitBy _ _ _ (B.adj pp)] at s
      have mul := Nat.mul_le_mul (show 1 + B.h p ≤ 3 by omega) (show 1 + B.h p - 1 ≤ 2 by omega)
      change 2 * G.trianglesAt p ≤ (1 + B.h p) * (1 + B.h p - 1) at s
      omega
    · obtain ⟨xt,dx⟩ := Finset.mem_filter.mp r
      have s := prod x (B.tu xt)
      rw [unpaidDegree B.F x xt,show degreeOn G B.F.U x = 3 from dx] at s
      omega
  rw [Finset.card_insert_of_notMem off,tight] at cap
  omega

theorem overlap (p r : Fin n) (pp : p ∈ B.P) (rp : r ∈ B.P) (en : 4 ≤ B.a p + B.a r) :
    ∃ q ∈ B.P, (p = q ∨ G.adj p q = true) ∧ (r = q ∨ G.adj r q = true) := by
  let X := touches G B.P p
  let Y := touches G B.P r
  have xp : X ⊆ B.P := Finset.filter_subset _ _
  have yp : Y ⊆ B.P := Finset.filter_subset _ _
  have cap : (X ∪ Y).card ≤ 5 := (Finset.card_le_card (Finset.union_subset xp yp)).trans B.size.le
  have add := Finset.card_union_add_card_inter X Y
  have sx : X.card = B.a p + 1 := touchDegree G _ p pp
  have sy : Y.card = B.a r + 1 := touchDegree G _ r rp
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (X ∩ Y).card by omega)
  obtain ⟨qx,qy⟩ := Finset.mem_inter.mp hq
  exact ⟨q,xp qx,((Finset.mem_filter.mp qx).2).imp_left Eq.symm,
    ((Finset.mem_filter.mp qy).2).imp_left Eq.symm⟩

theorem coverZ : ∃ q ∈ B.P, ∀ p ∈ B.Z, p = q ∨ G.adj p q = true := by
  obtain ⟨_,pos,cap,_⟩ := B.left
  obtain ⟨p,hp⟩ := Finset.card_pos.mp pos
  have pp := (Finset.mem_filter.mp hp).1
  by_cases few : B.Z.card ≤ 1
  · exact ⟨p,pp,fun r hr => Or.inl (Finset.card_le_one.mp few r hr p hp)⟩
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < B.Z.card by omega)
  have eq : ({a,b} : Finset (Fin n)) = B.Z := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
    simpa [ab] using cap
  have a2 := B.zfloor a ha
  have b2 := B.zfloor b hb
  obtain ⟨q,qp,aq,bq⟩ := B.overlap a b (Finset.mem_filter.mp ha).1
    (Finset.mem_filter.mp hb).1 (by omega)
  refine ⟨q,qp,?_⟩
  intro r hr
  rw [←eq,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact aq
  · exact bq

#print axioms zlarge
#print axioms coverZ
end Case
end Formal384b.H11SinglePendant.Five
