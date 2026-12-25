module

public import H11LinkDiracDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Link
open H11Rank Cycle
variable {n : Nat}

theorem degreeErase (G : Graph n) (W : Nodes n) (x y : Fin n) (hy : y ∈ W) :
    degreeOn G W x = bit G x y + degreeOn G (W.erase y) x := by
  have d := degreeAdd G (W.erase y) y x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hy] at d
  exact d

theorem edgeErase (G : Graph n) (W : Nodes n) (x : Fin n) (hx : x ∈ W) :
    edgeCount G W = edgeCount G (W.erase x) + degreeOn G W x := by
  have d := degreeErase G W x x hx
  rw [bitOff G x x (by simp [G.loopless]),Nat.zero_add] at d
  have e := edgeInsert G (W.erase x) x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hx] at e
  rw [e,d]

theorem fiveSplit (G : Graph n) (p q a b c : Fin n)
    (pout : p ∉ ({q,a,b,c} : Nodes n)) (qout : q ∉ ({a,b,c} : Nodes n))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    edgeCount G {p,q,a,b,c} =
      bit G p q + bit G p a + bit G p b + bit G p c +
      bit G q a + bit G q b + bit G q c + bit G a b + bit G a c + bit G b c := by
  have singleton (x : Fin n) : degreeOn G {c} x = bit G x c := by
    unfold degreeOn
    rw [Finset.card_filter]
    simp [bit]
  rw [edgeInsert G _ p pout,edgeInsert G _ q qout,tripleEdges G a b c ab ac bc,
      degreeAdd G _ q p qout,degreeAdd G {b,c} a q (by simp [ab,ac]),
      degreeAdd G {b,c} a p (by simp [ab,ac]),degreeAdd G {c} b q (by simp [bc]),
      degreeAdd G {c} b p (by simp [bc]),singleton,singleton]
  omega

theorem scoreShort (G : Graph n) (W : Nodes n) (no : ¬ Hex G W)
    (a b c d e f : Fin n) (sub : ({a,b,c,d,e,f} : Nodes n) ⊆ W)
    (six : ({a,b,c,d,e,f} : Nodes n).card = 6) : score G a b c d e f ≤ 5 := by
  have cap := scoreCap G a b c d e f
  by_contra bad
  exact no ⟨a,b,c,d,e,f,sub,six,by omega⟩

/-- A spanning p-q path in the five-set would close via x.
For dense five-sets the only obstruction is a single edge
on the other three vertices. -/
theorem pinch (G : Graph n) (x p q a b c : Fin n)
    (no : ¬ Hex G {x,p,q,a,b,c}) (six : ({x,p,q,a,b,c} : Nodes n).card = 6)
    (xp : G.adj x p = true) (xq : G.adj x q = true)
    (pout : p ∉ ({q,a,b,c} : Nodes n)) (qout : q ∉ ({a,b,c} : Nodes n))
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (dense : 8 ≤ edgeCount G {p,q,a,b,c}) :
    edgeCount G {p,q,a,b,c} = 8 ∧ edgeCount G {a,b,c} = 1 := by
  have short (r s t : Fin n) (perm : ({x,p,r,s,t,q} : Nodes n) = {x,p,q,a,b,c}) :
      bit G p r + bit G r s + bit G s t + bit G q t ≤ 3 := by
    have h := scoreShort G _ no x p r s t q perm.subset (by rw [perm,six])
    unfold score at h
    rw [bitBy _ _ _ xp,bitRev G q x,bitBy _ _ _ xq,bitRev G t q] at h
    omega
  have h1 := short a b c (by ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  have h2 := short c b a (by ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  have h3 := short b a c (by ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  have h4 := short c a b (by ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  have h5 := short a c b (by ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  have h6 := short b c a (by ext; simp only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_comm,or_left_comm])
  rw [bitRev G c b,bitRev G b a] at h2
  rw [bitRev G b a] at h3
  rw [bitRev G c a] at h4
  rw [bitRev G c b] at h5
  rw [bitRev G c a] at h6
  have formula := fiveSplit G p q a b c pout qout ab ac bc
  have pq := bitLe G p q
  have pa := bitLe G p a
  have pb := bitLe G p b
  have pc := bitLe G p c
  have qa := bitLe G q a
  have qb := bitLe G q b
  have qc := bitLe G q c
  have three := tripleEdges G a b c ab ac bc
  by_cases u : bit G a b = 0
  · omega
  by_cases v : bit G a c = 0
  · omega
  by_cases w : bit G b c = 0 <;> omega

theorem triangleIsolated (G : Graph n) (R : Nodes n) (size : R.card = 3)
    (one : edgeCount G R = 1) : ∃ z ∈ R, degreeOn G R z = 0 := by
  by_contra no
  have positive (z : Fin n) (hz : z ∈ R) : 1 ≤ degreeOn G R z := by
    by_contra h
    exact no ⟨z,hz,by omega⟩
  have lower := Finset.sum_le_sum positive
  rw [twiceEdges,constantCount,size,one] at lower
  omega

def Complete (G : Graph n) (W : Nodes n) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → G.adj a b = true

theorem tightFive (G : Graph n) (W : Nodes n) (five : W.card = 5)
    (x p q : Fin n) (out : x ∉ W) (pw : p ∈ W) (qw : q ∈ W) (pq : p ≠ q)
    (xp : G.adj x p = true) (xq : G.adj x q = true)
    (no : ¬ Hex G (insert x W)) (dense : 8 ≤ edgeCount G W) :
    edgeCount G W = 8 ∧ ∃ C : Nodes n, C ⊆ W ∧ C.card = 4 ∧ p ∈ C ∧ q ∈ C ∧ Complete G C := by
  let T := W.erase p
  let R := T.erase q
  have qt : q ∈ T := Finset.mem_erase.mpr ⟨pq.symm,qw⟩
  have three : R.card = 3 := by
    unfold R
    rw [Finset.card_erase_of_mem qt]
    unfold T
    rw [Finset.card_erase_of_mem pw,five]
  have rep : W = insert p (insert q R) := by
    unfold R
    rw [Finset.insert_erase qt]
    exact (Finset.insert_erase pw).symm
  have po : p ∉ insert q R := by
    unfold R
    rw [Finset.insert_erase qt]
    exact Finset.notMem_erase _ _
  have qo : q ∉ R := Finset.notMem_erase _ _
  have result : edgeCount G W = 8 ∧ edgeCount G R = 1 := by
    obtain ⟨a,b,c,ab,ac,bc,order⟩ := Finset.card_eq_three.mp three
    have six : (insert x W).card = 6 := by rw [Finset.card_insert_of_notMem out,five]
    rw [rep,order] at no dense six ⊢
    rw [order] at po qo
    exact pinch G x p q a b c no six xp xq po qo ab ac bc dense
  obtain ⟨z,zr,d0⟩ := triangleIsolated G R three result.2
  have zq := (Finset.mem_erase.mp zr).1
  obtain ⟨zp,zw⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp zr).2
  have cap : degreeOn G W z ≤ 2 := by
    have h1 := degreeInsLe G (insert q R) z p
    have h2 := degreeInsLe G R z q
    have b1 := bitLe G z p
    have b2 := bitLe G z q
    rw [rep]
    omega
  have four : (W.erase z).card = 4 := by rw [Finset.card_erase_of_mem zw,five]
  refine ⟨result.1,W.erase z,Finset.erase_subset _ _,four,
    Finset.mem_erase.mpr ⟨zp.symm,pw⟩,Finset.mem_erase.mpr ⟨zq.symm,qw⟩,?_⟩
  apply completeOfFull
  have eq := edgeErase G W z zw
  rw [four]
  omega

#print axioms pinch
#print axioms tightFive
end Formal384b.H11SinglePendant.Link
