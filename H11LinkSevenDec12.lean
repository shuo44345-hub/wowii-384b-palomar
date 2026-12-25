module

public import H11LinkPathDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Link
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {T : Nodes n} {x y : Fin n}

namespace Bridge

theorem sameContact (D : Bridge G T x y) (p q a : Fin n)
    (pt : p ∈ T) (qt : q ∈ T) (at' : a ∈ T) (pq : p ≠ q)
    (xp : G.adj x p = true) (xq : G.adj x q = true) (ya : G.adj y a = true) :
    a = p ∨ a = q := by
  by_contra fail
  have ap : a ≠ p := fun e => fail (Or.inl e)
  have aq : a ≠ q := fun e => fail (Or.inr e)
  let R := (T.erase p).erase q
  have qin : q ∈ T.erase p := Finset.mem_erase.mpr ⟨pq.symm,qt⟩
  have ar : a ∈ R := Finset.mem_erase.mpr ⟨aq,Finset.mem_erase.mpr ⟨ap,at'⟩⟩
  have size : (R.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ar]
    unfold R
    rw [Finset.card_erase_of_mem qin,Finset.card_erase_of_mem pt,D.five]
  obtain ⟨b,c,bc,rest⟩ := Finset.card_eq_two.mp size
  have abc : R = {a,b,c} := by rw [← rest,Finset.insert_erase ar]
  have rep : T = {p,q,a,b,c} := by
    rw [← abc]
    unfold R
    rw [Finset.insert_erase qin,Finset.insert_erase pt]
  have po : p ∉ ({q,a,b,c} : Nodes n) := by
    rw [← abc]
    unfold R
    rw [Finset.insert_erase qin]
    exact Finset.notMem_erase _ _
  have qo : q ∉ ({a,b,c} : Nodes n) := by rw [← abc]; exact Finset.notMem_erase _ _
  have noA : a ∉ ({b,c} : Nodes n) := by rw [← rest]; exact Finset.notMem_erase _ _
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at noA
  exact D.crossContact p q a b c xp xq ya rep po qo noA.1 noA.2 bc

theorem commonEdge (D : Bridge G T x y) (p q : Fin n) (pt : p ∈ T) (qt : q ∈ T)
    (pq : p ≠ q) (xp : G.adj x p = true) (yq : G.adj y q = true) : G.adj p q = true := by
  let R := (T.erase p).erase q
  have qin : q ∈ T.erase p := Finset.mem_erase.mpr ⟨pq.symm,qt⟩
  have size : R.card = 3 := by
    unfold R
    rw [Finset.card_erase_of_mem qin,Finset.card_erase_of_mem pt,D.five]
  obtain ⟨a,b,c,ab,ac,bc,abc⟩ := Finset.card_eq_three.mp size
  have rep : T = {p,q,a,b,c} := by
    rw [← abc]
    unfold R
    rw [Finset.insert_erase qin,Finset.insert_erase pt]
  have po : p ∉ ({q,a,b,c} : Nodes n) := by
    rw [← abc]
    unfold R
    rw [Finset.insert_erase qin]
    exact Finset.notMem_erase _ _
  have qo : q ∉ ({a,b,c} : Nodes n) := by rw [← abc]; exact Finset.notMem_erase _ _
  by_contra off
  have lower := D.many
  rw [rep,fiveSplit G _ _ _ _ _ po qo ab ac bc,bitOff _ _ _ off] at lower
  have r1 := D.short p a b q c xp yq (by
    rw [rep]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G b q] at r1
  have r2 := D.short p a c q b xp yq (by
    rw [rep]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c q] at r2
  have r3 := D.short p b a q c xp yq (by
    rw [rep]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G b a,bitRev G a q] at r3
  have r4 := D.short p b c q a xp yq (by
    rw [rep]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c q] at r4
  have r5 := D.short p c a q b xp yq (by
    rw [rep]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c a,bitRev G a q] at r5
  have r6 := D.short p c b q a xp yq (by
    rw [rep]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c b,bitRev G b q] at r6
  omega

theorem impossible (D : Bridge G T x y) (dx : degreeOn G T x = 2)
    (dy : degreeOn G T y = 2) : False := by
  obtain ⟨p,q,pt,qt,pq,xp,xq⟩ := twoNeighbors G T x dx.ge
  have sub : nbr G T y ⊆ ({p,q} : Nodes n) := by
    intro a ha
    obtain ⟨at',ya⟩ := Finset.mem_filter.mp ha
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact D.sameContact p q a pt qt at' pq xp xq ya
  have eq : nbr G T y = ({p,q} : Nodes n) := Finset.eq_of_subset_of_card_le sub
    (by rw [show (nbr G T y).card = 2 from dy]; exact Finset.card_le_two)
  have yp : G.adj y p = true := (Finset.mem_filter.mp
    (show p ∈ nbr G T y by rw [eq]; simp)).2
  have yq : G.adj y q = true := (Finset.mem_filter.mp
    (show q ∈ nbr G T y by rw [eq]; simp)).2
  have e := D.commonEdge p q pt qt pq xp yq
  have inside : ({x,y,p,q} : Nodes n) ⊆ insert x (insert y T) :=
    Finset.insert_subset_insert x (Finset.insert_subset_insert y
      (by intro z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact pt
          · exact qt))
  have four : ({x,y,p,q} : Nodes n).card = 4 := by
    simp [edgeNe G D.edge,edgeNe G xp,edgeNe G xq,edgeNe G yp,edgeNe G yq,pq]
  apply D.sparse.noFour _ inside four
  intro a ha b hb ne
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact False.elim (ne rfl)
  · exact D.edge
  · exact xp
  · exact xq
  · exact (G.symm _ _).trans D.edge
  · exact False.elim (ne rfl)
  · exact yp
  · exact yq
  · exact (G.symm _ _).trans xp
  · exact (G.symm _ _).trans yp
  · exact False.elim (ne rfl)
  · exact e
  · exact (G.symm _ _).trans xq
  · exact (G.symm _ _).trans yq
  · exact (G.symm _ _).trans e
  · exact False.elim (ne rfl)

end Bridge

theorem Sparse.seven (A : Sparse G T) (size : T.card = 7) : edgeCount G T ≤ 11 := by
  by_contra high
  obtain ⟨u,v,W,eq,outU,outV,uv,du,dv,five,many⟩ := A.adjacentLow size (by omega)
  rw [eq] at A
  have D : Bridge G W u v := ⟨A,outU,outV,uv,five,many⟩
  exact D.impossible du dv

#print axioms Bridge.commonEdge
#print axioms Bridge.impossible
#print axioms Sparse.seven
end Formal384b.H11SinglePendant.Link
