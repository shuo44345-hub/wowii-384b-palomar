module

public import H11LinkPinchDec12
public import H11SixCliqueDec12

@[expose] public section

/-! Five clique vertices, not six, are sufficient for the pinned-cut
method. A cubic having three contacts in the clique has true rank
three, hence all such cubics coincide. -/
namespace Formal384b.H11SinglePendant
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {F : Physical G}

structure FiveClique (F : Physical G) where
  C : Finset (Fin n)
  sub : C ⊆ F.U
  five : C.card = 5
  complete : Link.Complete G C

namespace FiveClique
variable (Q : FiveClique F)

def threats (F : Physical G) (f : Fin n) := F.U.filter
  (fun x => degreeOn G (insert F.s F.U) x = 3 ∧ G.adj x f = true)

theorem avoid (A : Frame F) :
    ∃ f ∈ Q.C, ∀ x ∈ threats F f, 3 ≤ degreeOn G Q.C x := by
  let bad := F.U.filter (fun x => degreeOn G (insert F.s F.U) x = 3 ∧ degreeOn G Q.C x ≤ 2)
  obtain ⟨inj,lb,prod⟩ := rankFacts A
  have scarce : bad.card ≤ 2 := by
    apply rankCapacity G F.U bad 2 inj lb (Finset.filter_subset _ _)
    intro x hx
    obtain ⟨xu,dx,_⟩ := Finset.mem_filter.mp hx
    have p := prod x xu
    rw [dx] at p
    omega
  have row (x : Fin n) (hx : x ∈ bad) : (nbr G Q.C x).card ≤ 2 :=
    (Finset.mem_filter.mp hx).2.2
  have total := Finset.sum_le_sum row
  rw [constantCount] at total
  obtain ⟨f,fc,away⟩ := escapes Q.C bad (nbr G Q.C) (by rw [Q.five]; omega)
  refine ⟨f,fc,?_⟩
  intro x hx
  obtain ⟨xu,d,e⟩ := Finset.mem_filter.mp hx
  by_contra h
  exact away x (Finset.mem_filter.mpr ⟨xu,d,by omega⟩) (Finset.mem_filter.mpr ⟨fc,e⟩)

theorem outside (f x : Fin n) (hx : x ∈ threats F f) : x ∉ Q.C := by
  intro xc
  have sub : Q.C.erase x ⊆ nbr G (insert F.s F.U) x := by
    intro y hy
    obtain ⟨yx,yc⟩ := Finset.mem_erase.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr (Q.sub yc)),
      Q.complete x xc y yc yx.symm⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem xc,Q.five] at cap
  have deg : (nbr G (insert F.s F.U) x).card = 3 := (Finset.mem_filter.mp hx).2.1
  omega

theorem fullContact (A : Frame F) (f x : Fin n) (hx : x ∈ threats F f)
    (large : 3 ≤ degreeOn G Q.C x) : G.trianglesAt x = 3 := by
  obtain ⟨xu,deg,_⟩ := Finset.mem_filter.mp hx
  have sub : nbr G Q.C x ⊆ nbr G (insert F.s F.U) x := by
    intro y hy
    obtain ⟨yc,xy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr (Q.sub yc)),xy⟩
  have allN := Finset.eq_of_subset_of_card_le sub (show degreeOn G (insert F.s F.U) x ≤
    degreeOn G Q.C x by omega)
  have size : (nbr G Q.C x).card = 3 := by rw [allN]; exact deg
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp size
  have mem (y : Fin n) (hy : y ∈ ({a,b,c} : Finset (Fin n))) : y ∈ Q.C := by
    rw [← eq] at hy
    exact (Finset.mem_filter.mp hy).1
  have ma := mem a (by simp)
  have mb := mem b (by simp)
  have mc := mem c (by simp)
  rw [actualLinkEdges G (insert F.s F.U) x (Finset.mem_insert.mpr (Or.inr xu)) (A.support x xu),
      ← allN,eq,tripleEdges G a b c ab ac bc,bitBy _ _ _ (Q.complete a ma b mb ab),
      bitBy _ _ _ (Q.complete a ma c mc ac),bitBy _ _ _ (Q.complete b mb c mc bc)]

theorem chooseSide (A : Frame F) :
    ∃ f ∈ Q.C, ∃ L ⊆ Q.C.erase f, L.card = 2 ∧
      ∀ x ∈ threats F f, ∀ y ∈ L, G.adj x y = true := by
  obtain ⟨f,fc,good⟩ := Q.avoid A
  refine ⟨f,fc,?_⟩
  by_cases live : ∃ x, x ∈ threats F f
  · obtain ⟨x,hx⟩ := live
    have atF : f ∈ nbr G Q.C x := Finset.mem_filter.mpr ⟨fc,(Finset.mem_filter.mp hx).2.2⟩
    have floorX : 3 ≤ (nbr G Q.C x).card := good x hx
    have room : 2 ≤ ((nbr G Q.C x).erase f).card := by
      rw [Finset.card_erase_of_mem atF]
      omega
    obtain ⟨L,sub,two⟩ := Finset.exists_subset_card_eq room
    refine ⟨L,?_,two,?_⟩
    · intro y hy
      obtain ⟨yf,yn⟩ := Finset.mem_erase.mp (sub hy)
      exact Finset.mem_erase.mpr ⟨yf,(Finset.mem_filter.mp yn).1⟩
    intro z hz y hy
    have zx := (rankFacts A).1 (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hx).1
      ((Q.fullContact A f z hz (good z hz)).trans (Q.fullContact A f x hx (good x hx)).symm)
    rw [zx]
    exact (Finset.mem_filter.mp (Finset.mem_erase.mp (sub hy)).2).2
  · have room : 2 ≤ (Q.C.erase f).card := by rw [Finset.card_erase_of_mem fc,Q.five]; decide
    obtain ⟨L,sub,two⟩ := Finset.exists_subset_card_eq room
    exact ⟨L,sub,two,fun x hx => False.elim (live ⟨x,hx⟩)⟩

end FiveClique

#print axioms FiveClique.avoid
#print axioms FiveClique.fullContact
#print axioms FiveClique.chooseSide
end Formal384b.H11SinglePendant
