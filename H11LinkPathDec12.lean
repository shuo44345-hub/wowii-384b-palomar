module

public import H11LinkSparseDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Link
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {T : Nodes n}

/-- Two adjacent exterior vertices reduce a six-cycle test to a
three-edge path in T between any two prescribed contacts. -/
structure Bridge (G : Graph n) (T : Nodes n) (x y : Fin n) : Prop where
  sparse : Sparse G (insert x (insert y T))
  outX : x ∉ T
  outY : y ∉ T
  edge : G.adj x y = true
  five : T.card = 5
  many : 7 ≤ edgeCount G T

namespace Bridge
variable {x y : Fin n}

theorem short (D : Bridge G T x y) (p r s t w : Fin n) (xp : G.adj x p = true)
    (yt : G.adj y t = true) (perm : T = {p,r,s,t,w}) :
    bit G p r + bit G r s + bit G s t ≤ 2 := by
  let C : Nodes n := {p,r,s,t}
  have add : T = insert w C := by
    rw [perm]
    ext z
    simp only [C,Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
  have sub : C ⊆ T := by rw [add]; exact Finset.subset_insert _ _
  have four : C.card = 4 := by
    have upper : C.card ≤ 4 := Finset.card_le_four
    have lower := Finset.card_insert_le w C
    rw [← add,D.five] at lower
    omega
  have eq : ({x,p,r,s,t,y} : Nodes n) = insert x (insert y C) := by
    ext z
    simp only [C,Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm]
  have inside : ({x,p,r,s,t,y} : Nodes n) ⊆ insert x (insert y T) := by
    rw [eq]
    exact Finset.insert_subset_insert x (Finset.insert_subset_insert y sub)
  have six : ({x,p,r,s,t,y} : Nodes n).card = 6 := by
    have ox : x ∉ C := fun h => D.outX (sub h)
    have oy : y ∉ C := fun h => D.outY (sub h)
    rw [eq,Finset.card_insert_of_notMem (by simp [edgeNe G D.edge,ox]),
      Finset.card_insert_of_notMem oy,four]
  have cap := scoreShort G _ D.sparse.no x p r s t y inside six
  unfold score at cap
  rw [bitBy _ _ _ xp,bitRev G t y,bitBy _ _ _ yt,bitRev G y x,bitBy _ _ _ D.edge] at cap
  omega

theorem crossSum (pq pa pb pc qa qb qc ab ac bc : Nat)
    (h0 : pq ≤ 1) (h1 : pa ≤ 1) (h2 : pb ≤ 1) (h3 : pc ≤ 1)
    (h4 : qa ≤ 1) (h5 : qb ≤ 1) (h6 : qc ≤ 1) (h7 : ab ≤ 1) (h8 : ac ≤ 1) (h9 : bc ≤ 1)
    (r1 : pq + qb + ab ≤ 2) (r2 : pq + pb + ab ≤ 2)
    (r3 : pq + qc + ac ≤ 2) (r4 : pq + pc + ac ≤ 2)
    (r5 : pb + bc + ac ≤ 2) (r6 : qb + bc + ac ≤ 2)
    (r7 : pc + bc + ab ≤ 2) (r8 : qc + bc + ab ≤ 2)
    (r9 : pb + qb + qa ≤ 2) (r10 : qb + pb + pa ≤ 2)
    (r11 : pc + qc + qa ≤ 2) (r12 : qc + pc + pa ≤ 2) :
    pq + pa + pb + pc + qa + qb + qc + ab + ac + bc ≤ 6 := by
  by_cases no : pa + qa = 0
  · by_cases u : pq = 0
    · by_cases v : bc = 0 <;> omega
    · omega
  have b : pb + qb ≤ 1 := by omega
  have c : pc + qc ≤ 1 := by omega
  by_cases u : pq = 0
  · by_cases v : bc = 0
    · omega
    have left : pb + qb + ac ≤ 1 := by by_cases cut : ac = 0 <;> omega
    have right : pc + qc + ab ≤ 1 := by by_cases cut : ab = 0 <;> omega
    omega
  · have left : pb + qb + ab ≤ 1 := by by_cases cut : ab = 0 <;> omega
    have right : pc + qc + ac ≤ 1 := by by_cases cut : ac = 0 <;> omega
    omega

theorem crossContact (D : Bridge G T x y) (p q a b c : Fin n)
    (xp : G.adj x p = true) (xq : G.adj x q = true) (ya : G.adj y a = true)
    (perm : T = {p,q,a,b,c}) (pout : p ∉ ({q,a,b,c} : Nodes n)) (qout : q ∉ ({a,b,c} : Nodes n))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  have r1 := D.short p q b a c xp ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G b a] at r1
  have r2 := D.short q p b a c xq ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G q p,bitRev G b a] at r2
  have r3 := D.short p q c a b xp ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c a] at r3
  have r4 := D.short q p c a b xq ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G q p,bitRev G c a] at r4
  have r5 := D.short p b c a q xp ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c a] at r5
  have r6 := D.short q b c a p xq ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c a] at r6
  have r7 := D.short p c b a q xp ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c b,bitRev G b a] at r7
  have r8 := D.short q c b a p xq ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c b,bitRev G b a] at r8
  have r9 := D.short p b q a c xp ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G b q] at r9
  have r10 := D.short q b p a c xq ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G b p] at r10
  have r11 := D.short p c q a b xp ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c q] at r11
  have r12 := D.short q c p a b xq ya (by
    rw [perm]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm,or_left_comm])
  rw [bitRev G c p] at r12
  have upper := crossSum _ _ _ _ _ _ _ _ _ _
    (bitLe G p q) (bitLe G p a) (bitLe G p b) (bitLe G p c) (bitLe G q a)
    (bitLe G q b) (bitLe G q c) (bitLe G a b) (bitLe G a c) (bitLe G b c)
    r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  have lower := D.many
  rw [perm,fiveSplit G _ _ _ _ _ pout qout ab ac bc] at lower
  omega

#print axioms short
#print axioms crossContact
end Bridge
end Formal384b.H11SinglePendant.Link
