module

public import HAnchorMixedOrdinaryDec12
public import HAnchorCollision

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q x u y z : Fin n}
namespace Frame
variable (D : Frame m G t p q x u y z A B)

def Regular (a : Fin n) : Prop := a ∈ D.U ∧ a ∉ D.IA ∧ a ≠ x ∧ a ≠ u ∧ 1 ≤ degreeOn G A a
noncomputable def W : Nodes n := (D.V.erase y).erase z

include D

theorem looseBudget (h : ¬ D.toSolo.X ⊆ D.toSolo.T) : edgeCount G D.P ≤ m - 1 := by
  obtain ⟨b,bx,bt⟩ := Finset.not_subset.mp h
  have s : (D.toSolo.T ∩ D.toSolo.X).card < D.toSolo.X.card := by
    exact Finset.card_lt_card ⟨Finset.inter_subset_right,
      fun sub => bt (Finset.mem_inter.mp (sub bx)).1⟩
  have pay := D.toSolo.x_le_l
  have l := D.toSolo.lightBound
  have max := D.hSize
  have size := D.pSize
  have m6 := D.width
  have h' := SingleA.Frame.smallPool G D.P D.H 3 (by omega) (by omega)
    (D.nThin (Finset.Subset.refl _))
  omega

theorem contact (all : D.toSolo.X ⊆ D.toSolo.T) {a b} (ha : D.Regular a) (bb : b ∈ B)
    (ba : G.adj b a = true) : b ∈ D.V ∧ b ≠ y := by
  obtain ⟨au,off,ax,an',act⟩ := ha
  have bk : b ∉ D.K := fun h => D.missK au off ax an' act h ba
  have bx : b ∉ D.toSolo.X := fun h => D.unexposed au (all h) ba
  exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨bb,bx⟩,bk⟩,
    fun h => D.unexposed au (h.symm ▸ D.yT) ba⟩

theorem forceBlock (all : D.toSolo.X ⊆ D.toSolo.T) {a b c}
    (ha : D.Regular a) (hb : D.Regular b) (ne : a ≠ b) (miss : G.adj a b ≠ true)
    (cb : c ∈ B) (ca : G.adj c a = true) (cc : G.adj c b = true) :
    ∃ r ∈ blocks G A D.V a b, r ≠ c ∧ G.adj r c ≠ true := by
  have aa := D.Usub ha.1
  have ba := D.Usub hb.1
  have ao := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha.1).1).2
  have bo := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb.1).1).2
  obtain ⟨r,rb,rc,h⟩ := D.toSolo.exchangeRaw a b c aa ba cb ao bo ne miss
    ha.2.2.2.2 hb.2.2.2.2 ca cc
  rcases h with ⟨two,ra|rr,_⟩|⟨three,ra,rr,no⟩
  · exact False.elim (D.unexposed ha.1 (Finset.mem_filter.mpr ⟨rb,two⟩) ra)
  · exact False.elim (D.unexposed hb.1 (Finset.mem_filter.mpr ⟨rb,two⟩) rr)
  exact ⟨r,Finset.mem_filter.mpr ⟨(D.contact all ha rb ra).1,three,ra,rr⟩,rc,no⟩

theorem twoBlocks (all : D.toSolo.X ⊆ D.toSolo.T) {a b c}
    (ha : D.Regular a) (hb : D.Regular b) (ne : a ≠ b) (miss : G.adj a b ≠ true)
    (cb : c ∈ B) (ca : G.adj c a = true) (cc : G.adj c b = true) :
    ∃ r ∈ blocks G A D.V a b, ∃ s ∈ blocks G A D.V a b, s ≠ r ∧ G.adj s r ≠ true := by
  obtain ⟨r,hr,_⟩ := D.forceBlock all ha hb ne miss cb ca cc
  obtain ⟨rv,_,ra,rr⟩ := Finset.mem_filter.mp hr
  obtain ⟨s,hs,sr,off⟩ := D.forceBlock all ha hb ne miss (D.Vsub rv) ra rr
  exact ⟨r,hr,s,hs,sr,off⟩

theorem leafCap (all : D.toSolo.X ⊆ D.toSolo.T) {c} (cb : c ∈ B)
    {L : Nodes n} (reg : ∀ a ∈ L, D.Regular a) (seen : ∀ a ∈ L, G.adj c a = true)
    (free : ∀ a ∈ L, ∀ b ∈ L, G.adj a b ≠ true) : L.card ≤ 3 := by
  have la : L ⊆ A := fun _ h => D.Usub (reg _ h).1
  have both : Double G A D.V L := by
    intro a ha b hb ne
    obtain ⟨r,hr,s,hs,sr,_⟩ := D.twoBlocks all (reg a ha) (reg b hb) ne (free a ha b hb)
      cb (seen a ha) (seen b hb)
    exact Finset.one_lt_card.mpr ⟨s,hs,r,hr,sr⟩
  have h := both.charge la
  let C := crowd G A D.V L
  have high : C ⊆ actualHigh G := fun _ hc => D.toSolo.bHigh (D.Vsub (Finset.mem_filter.mp hc).1)
  have left := D.toSolo.cap C 4 high (fun b hb =>
    (crowdRanks la free b hb (D.vThin (Finset.mem_filter.mp hb).1)).1)
  have right := D.toSolo.cap (C.filter (fun b => degreeOn G L b = 3)) 2
    (Finset.Subset.trans (Finset.filter_subset _ _) high) (by
      intro b hb
      obtain ⟨bc,full⟩ := Finset.mem_filter.mp hb
      exact (crowdRanks la free b bc (D.vThin (Finset.mem_filter.mp bc).1)).2 full)
  by_contra large
  have lo : 6 ≤ L.card.choose 2 := Nat.choose_le_choose 2 (show 4 ≤ L.card by omega)
  unfold C at left right
  omega

#print axioms twoBlocks
#print axioms leafCap
end Frame
end Formal384b.Anchored.Mixed
