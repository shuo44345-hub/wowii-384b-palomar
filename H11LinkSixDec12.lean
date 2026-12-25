module

public import H11LinkPinchDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Link
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {W V : Nodes n}

def Free (G : Graph n) (W : Nodes n) : Prop :=
  (¬ Hex G W) ∧ ∀ C : Nodes n, C ⊆ W → C.card = 5 → ¬ Complete G C

theorem Free.subset (free : Free G W) (sub : V ⊆ W) : Free G V := by
  constructor
  · rintro ⟨a,b,c,d,e,f,inV,six,tot⟩
    exact free.1 ⟨a,b,c,d,e,f,Finset.Subset.trans inV sub,six,tot⟩
  · exact fun C h => free.2 C (Finset.Subset.trans h sub)

theorem freeFive (free : Free G W) (five : W.card = 5) : edgeCount G W ≤ 9 := by
  by_contra bad
  exact free.2 W (Finset.Subset.refl _) five (completeOfFull G W (by rw [five]; omega))

theorem twoNeighbors (G : Graph n) (W : Nodes n) (x : Fin n) (d : 2 ≤ degreeOn G W x) :
    ∃ p q, p ∈ W ∧ q ∈ W ∧ p ≠ q ∧ G.adj x p = true ∧ G.adj x q = true := by
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < (nbr G W x).card from d)
  obtain ⟨pw,xp⟩ := Finset.mem_filter.mp hp
  obtain ⟨qw,xq⟩ := Finset.mem_filter.mp hq
  exact ⟨p,q,pw,qw,pq,xp,xq⟩

theorem freeSix (free : Free G W) (size : W.card = 6) : edgeCount G W ≤ 10 := by
  obtain ⟨x,xw,low⟩ := sixLow G W size free.1
  have five : (W.erase x).card = 5 := by rw [Finset.card_erase_of_mem xw,size]
  have upper := freeFive (free.subset (Finset.erase_subset x W)) five
  have eq := edgeErase G W x xw
  by_contra high
  have d := degreeErase G W x x xw
  rw [bitOff _ _ _ (show G.adj x x ≠ true by simp [G.loopless])] at d
  obtain ⟨p,q,pw,qw,pq,xp,xq⟩ := twoNeighbors G (W.erase x) x (by omega)
  have pinch8 := (tightFive G _ five x p q (Finset.notMem_erase _ _) pw qw pq xp xq
    (by rw [Finset.insert_erase xw]; exact free.1) (by omega)).1
  omega

theorem cubicNeighbor (free : Free G W) (seven : W.card = 7) (high : 13 ≤ edgeCount G W)
    (y : Fin n) (yw : y ∈ W) :
    ∃ x ∈ W, G.adj x y = true ∧ degreeOn G W x = 3 := by
  have six : (W.erase y).card = 6 := by rw [Finset.card_erase_of_mem yw,seven]
  obtain ⟨x,hx,small⟩ := sixLow G _ six (free.subset (Finset.erase_subset y W)).1
  have xw := (Finset.mem_erase.mp hx).2
  have cap := freeSix (free.subset (Finset.erase_subset x W))
    (by rw [Finset.card_erase_of_mem xw,seven])
  have eq := edgeErase G W x xw
  have bound := degreeErase G W x y yw
  have one := bitLe G x y
  refine ⟨x,xw,?_,by omega⟩
  by_contra off
  rw [bitOff _ _ _ off] at bound
  omega

theorem cliqueRoute (G : Graph n) (C : Nodes n) (four : C.card = 4)
    (complete : Complete G C) (p t : Fin n) (pc : p ∈ C) (tc : t ∈ C) (pt : p ≠ t) :
    ∃ r s, C = {p,r,s,t} ∧ G.adj p r = true ∧ G.adj r s = true ∧ G.adj s t = true := by
  have inP : t ∈ C.erase p := Finset.mem_erase.mpr ⟨pt.symm,tc⟩
  have size : ((C.erase p).erase t).card = 2 := by
    rw [Finset.card_erase_of_mem inP,Finset.card_erase_of_mem pc,four]
  obtain ⟨r,s,rs,pair⟩ := Finset.card_eq_two.mp size
  have data (z : Fin n) (hz : z ∈ ({r,s} : Nodes n)) : z ≠ t ∧ z ≠ p ∧ z ∈ C := by
    rw [← pair] at hz
    obtain ⟨zt,he⟩ := Finset.mem_erase.mp hz
    exact ⟨zt,Finset.mem_erase.mp he⟩
  obtain ⟨_,rp,rc⟩ := data r (by simp)
  obtain ⟨st,_,sc⟩ := data s (by simp)
  refine ⟨r,s,?_,complete p pc r rc rp.symm,complete r rc s sc rs,complete s sc t tc st⟩
  calc
    C = insert p (insert t ((C.erase p).erase t)) := by
      rw [Finset.insert_erase inP,Finset.insert_erase pc]
    _ = {p,r,s,t} := by
      rw [pair]
      ext z
      simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]

theorem cliqueJoin (G : Graph n) (C : Nodes n) (four : C.card = 4)
    (complete : Complete G C) (x y : Fin n) (xo : x ∉ C) (yo : y ∉ C)
    (xy : G.adj x y = true) (dx : 2 ≤ degreeOn G C x) (dy : 1 ≤ degreeOn G C y) :
    Hex G (insert x (insert y C)) := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (nbr G C y).card from dy)
  obtain ⟨tc,yt⟩ := Finset.mem_filter.mp ht
  obtain ⟨a,b,ac,bc,ab,xa,xb⟩ := twoNeighbors G C x dx
  have someP : ∃ p ∈ C, p ≠ t ∧ G.adj x p = true := by
    by_cases at' : a = t
    · exact ⟨b,bc,fun eq => ab (at'.trans eq.symm),xb⟩
    · exact ⟨a,ac,at',xa⟩
  obtain ⟨p,pc,pt,xp⟩ := someP
  obtain ⟨r,s,perm,pr,rs,st⟩ := cliqueRoute G C four complete p t pc tc pt
  have size : (insert x (insert y C)).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [edgeNe G xy,xo]),Finset.card_insert_of_notMem yo,four]
  have eq : ({x,p,r,s,t,y} : Nodes n) = insert x (insert y C) := by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
  refine ⟨x,p,r,s,t,y,eq.subset,by rw [eq,size],?_⟩
  unfold score
  rw [bitBy _ _ _ xp,bitBy _ _ _ pr,bitBy _ _ _ rs,bitBy _ _ _ st,
      bitRev G t y,bitBy _ _ _ yt,bitRev G y x,bitBy _ _ _ xy]

#print axioms freeSix
#print axioms cubicNeighbor
#print axioms cliqueJoin
end Formal384b.H11SinglePendant.Link
