module

public import Q15RootRanksAstraV2Dec12

@[expose] public section

/-! These identities concern the original graph. No relabelled surrogate
triangle counts or extra guards are supplied. -/
namespace Formal384b.Q15Root
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n}

theorem edgeUnion (G : Graph n) (A B : Finset (Fin n)) (dis : Disjoint A B) :
    edgeCount G (A ∪ B) = edgeCount G A + edgeCount G B +
      ∑ x ∈ A, degreeOn G B x := by
  have rev : (∑ x ∈ A, ∑ y ∈ B, oriented G y x) =
      ∑ y ∈ B, ∑ x ∈ A, oriented G y x := Finset.sum_comm
  unfold edgeCount
  simp only [Finset.sum_union dis,degreeSplit,Finset.sum_add_distrib]
  rw [rev]
  omega

namespace Ear

def fixed (E : Ear G) : Finset (Fin n) := {E.a,E.b,E.z}

theorem trueNeighbors (E : Ear G) (x : Fin n) (xu : x ∈ E.unguarded)
    (y : Fin n) (xy : G.adj x y = true) : y ∈ E.free := by
  obtain ⟨xf,xp⟩ := Finset.mem_sdiff.mp xu
  have no : ¬ (G.adj E.a x = true ∨ G.adj E.b x = true ∨ G.adj E.z x = true) :=
    fun h => xp (Finset.mem_filter.mpr ⟨xf,h⟩)
  have yx := (G.symm y x).trans xy
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with ya | yb | yt | yz
  · rw [ya] at yx; exact no (Or.inl yx)
  · rw [yb] at yx; exact no (Or.inr (Or.inl yx))
  · rw [yt] at yx
    rcases E.tip x yx with xa | xb
    · exact (Finset.mem_sdiff.mp xf).2 (by simp [xa])
    · exact (Finset.mem_sdiff.mp xf).2 (by simp [xb])
  · rw [yz] at yx; exact no (Or.inr (Or.inr yx))

theorem partition (E : Ear G) (x : Fin n) :
    nbr G E.free x = nbr G E.paid x ∪ nbr G E.unguarded x ∧
    Disjoint (nbr G E.paid x) (nbr G E.unguarded x) := by
  constructor
  · ext y
    by_cases yp : y ∈ E.paid
    · have yf : y ∈ E.free := (Finset.mem_filter.mp yp).1
      simp [nbr,unguarded,yp,yf]
    · simp [nbr,unguarded,yp]
  · apply Finset.disjoint_left.mpr
    intro y yp yu
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp yu).1).2 (Finset.mem_filter.mp yp).1

theorem columnDegree (E : Ear G) (x : Fin n) (xu : x ∈ E.unguarded) :
    G.degree x = degreeOn G E.paid x + degreeOn G E.unguarded x := by
  let L := G.neighbors x
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have eq : L.toFinset = nbr G E.free x := by
    ext y
    cases h : G.adj x y with
    | false => simp [L,Graph.neighbors,nbr,h]
    | true => simp [L,Graph.neighbors,nbr,h,E.trueNeighbors x xu y h]
  change L.length = _
  rw [← List.toFinset_card_of_nodup nd,eq,(E.partition x).1,
      Finset.card_union_of_disjoint (E.partition x).2]
  rfl

theorem columnRank (E : Ear G) (x : Fin n) (xu : x ∈ E.unguarded) :
    G.trianglesAt x = edgeCount G (nbr G E.unguarded x) + edgeCount G (nbr G E.paid x) +
      ∑ a ∈ nbr G E.paid x, degreeOn G (nbr G E.unguarded x) a := by
  have xf := (Finset.mem_sdiff.mp xu).1
  have sup : Supported G E.free x := fun y _ xy _ _ => E.trueNeighbors x xu y xy
  rw [actualLinkEdges G E.free x xf sup,(E.partition x).1,
      edgeUnion G _ _ (E.partition x).2,Nat.add_comm (edgeCount G (nbr G E.paid x))]

theorem fixedOutside (E : Ear G) {v : Fin n} (mem : v ∈ E.fixed) : v ∉ E.free := by
  simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with va | vb | vz
  · simp [free,va]
  · simp [free,vb]
  · simp [free,vz]

theorem paidHasGuard (E : Ear G) (x : Fin n) (xp : x ∈ E.paid) : 1 ≤ degreeOn G E.fixed x := by
  apply Finset.card_pos.mpr
  rcases (Finset.mem_filter.mp xp).2 with h | h | h
  · exact ⟨E.a,Finset.mem_filter.mpr ⟨by simp [fixed],(G.symm _ _).trans h⟩⟩
  · exact ⟨E.b,Finset.mem_filter.mpr ⟨by simp [fixed],(G.symm _ _).trans h⟩⟩
  · exact ⟨E.z,Finset.mem_filter.mpr ⟨by simp [fixed],(G.symm _ _).trans h⟩⟩

/-- Four original free keepers. Unguarded sites need two free guards;
singly fixed paid sites need one; doubly fixed sites need none. -/
theorem originalOfLocal {J : Graph 15} (E : Ear J) (K : Finset (Fin 15))
    (sub : K ⊆ E.free) (four : K.card = 4)
    (unpaid : ∀ x ∈ E.unguarded, x ∉ K → 2 ≤ degreeOn J K x)
    (paidOne : ∀ x ∈ E.paid, x ∉ K → degreeOn J E.fixed x = 1 → 1 ≤ degreeOn J K x) :
    ∃ S : VertexSet 15, Omittable J S ∧ cardinal S = 8 ∧ gammaTwo J ≤ 7 := by
  let D := E.fixed ∪ K
  have dis : Disjoint E.fixed K :=
    Finset.disjoint_left.mpr (fun _ h k => E.fixedOutside h (sub k))
  have size : D.card = 7 := by
    rw [show D = E.fixed ∪ K from rfl,Finset.card_union_of_disjoint dis,four]
    simp [fixed,edgeNe J E.ab,E.az,E.bz]
  have two (x : Fin 15) (out : x ∉ D) : 2 ≤ degreeOn J D x := by
    by_cases xt : x = E.t
    · subst x
      have small : ({E.a,E.b} : Finset (Fin 15)).card = 2 := by simp [edgeNe J E.ab]
      rw [← small]
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with ya | yb
      · subst y
        exact Finset.mem_filter.mpr ⟨by simp [D,fixed],(J.symm _ _).trans E.atip⟩
      · subst y
        exact Finset.mem_filter.mpr ⟨by simp [D,fixed],(J.symm _ _).trans E.btip⟩
    have xk : x ∉ K := fun h => out (Finset.mem_union.mpr (Or.inr h))
    have xf : x ∈ E.free := by
      have away : x ∉ E.fixed := fun h => out (Finset.mem_union.mpr (Or.inl h))
      simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at away
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (ha | hb | ht | hz)
      · exact away (Or.inl ha)
      · exact away (Or.inr (Or.inl hb))
      · exact xt ht
      · exact away (Or.inr (Or.inr hz))
    have split : degreeOn J D x = degreeOn J E.fixed x + degreeOn J K x := by
      have d : Disjoint (nbr J E.fixed x) (nbr J K x) :=
        Finset.disjoint_left.mpr (fun _ hf hk =>
          E.fixedOutside (Finset.mem_filter.mp hf).1 (sub (Finset.mem_filter.mp hk).1))
      unfold degreeOn D
      unfold nbr at d
      rw [Finset.filter_union,Finset.card_union_of_disjoint d]
    rw [split]
    by_cases xp : x ∈ E.paid
    · have h := E.paidHasGuard x xp
      have g := paidOne x xp xk
      omega
    · have h := unpaid x (Finset.mem_sdiff.mpr ⟨xf,xp⟩) xk
      omega
  have dom : TwoDominating J (mark D) := by
    intro x hx
    have out : x ∉ D := by simpa [mark] using hx
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (two x out)
    obtain ⟨ad,xa⟩ := Finset.mem_filter.mp ha
    obtain ⟨bd,xb⟩ := Finset.mem_filter.mp hb
    exact ⟨a,b,ab,xa,xb,by simp [mark,ad],by simp [mark,bd]⟩
  have sizeD : cardinal (mark D) = 7 := by
    let L := (List.finRange 15).filter (mark D)
    have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange 15)
    have eq : L.toFinset = D := by ext x; simp [L,mark]
    change L.length = _
    rw [← List.toFinset_card_of_nodup nd,eq,size]
  have sz := cardinal_complement (mark D)
  have gm := (gammaTwo_spec J).2 (mark D) dom
  exact ⟨complement (mark D),(twoDominating_complement_iff J _).mp dom,by omega,by omega⟩

#print axioms columnDegree
#print axioms columnRank
#print axioms originalOfLocal
end Ear
end Formal384b.Q15Root
