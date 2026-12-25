module

public import Q13NineWideDec12
public import Q13NineWideWordDec12
public import Q13AllSevenDefsDec12

@[expose] public section

/-! A normalized seven-site prefix consumes no variable bit. Columns 0..6
give the seven edges to site 7; columns 7..14 give all eight edges to site 8.
No assumption is made on the order of remote or extra-guarded vertices. -/
namespace Formal384b.Q13NineMap
open Q13Nine (I)
open Q13NineWord (span adj upper)
open Q13SixWord (Rel every_assignment bit_lit)
open K7AtlasCover (rawEdge)
set_option maxHeartbeats 240000

def pt (a : I ≃ I) (i : Nat) : I := if h : i < 9 then a ⟨i,h⟩ else 0

theorem small (a : I ≃ I) (i : Nat) (hi : i < 9) : pt a i = a ⟨i,hi⟩ := dif_pos hi

theorem pt_inj (a : I ≃ I) {i j : Nat} (hi : i < 9) (hj : j < 9)
    (eq : pt a i = pt a j) : i = j := by
  rw [small a _ hi,small a _ hj] at eq
  exact congrArg Fin.val (a.injective eq)

theorem back (a : I ≃ I) (x : I) : ∃ i < 9, pt a i = x := by
  obtain ⟨i,rfl⟩ := a.surjective x
  exact ⟨i.val,i.isLt,small a i.val i.isLt⟩

theorem roster (a : I ≃ I) : (List.finRange 9).Perm (span.map (pt a)) := by
  let L := span.map (pt a)
  have all (x : I) : x ∈ L := by
    obtain ⟨i,hi,eq⟩ := back a x
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,eq⟩
  have fullset : L.toFinset = Finset.univ := by ext x; simp [all x]
  have length : L.toFinset.card = L.length := by rw [fullset]; simp [L,I,span]
  have ndm : (L : Multiset I).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp length
  have nd : L.Nodup := by simpa using ndm
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange 9) nd).mpr
  intro x
  simp [all x]

def Tracks (J : Graph 9) (a : I ≃ I) (M : Rel) (p : Nat) : Prop :=
  ∀ i < 9, ∀ j < 9, (M i j).testBit p = J.adj (pt a i) (pt a j)

def Prefix (J : Graph 9) (a : I ≃ I) (g : Nat) : Prop :=
  ∀ i j : I, i.val < j.val → j.val < 7 → J.adj (a i) (a j) = rawEdge 7 g i.val j.val

theorem encode (J : Graph 9) (a : I ≃ I) (g : Nat) (first : Prefix J a g) :
    ∃ p < 2^15, Tracks J a (adj g) p := by
  let f (k : Nat) := if k < 7 then J.adj (pt a k) (pt a 7)
    else J.adj (pt a (k-7)) (pt a 8)
  obtain ⟨p,hp,bits⟩ := every_assignment 15 f
  have hp18 : p < 2^18 := Nat.lt_trans hp (by decide)
  have forward (i j : Nat) (ij : i < j) (hj : j < 9) :
      (upper g i j).testBit p = J.adj (pt a i) (pt a j) := by
    by_cases early : j < 7
    · rw [upper,if_pos early,bit_lit hp18,small a i (by omega),small a j hj]
      exact (first ⟨i,by omega⟩ ⟨j,hj⟩ ij early).symm
    rw [upper,if_neg early,bits _ (by omega)]
    rcases (show j = 7 ∨ j = 8 by omega) with rfl | rfl
    · simp [f,ij]
    · have later : ¬ i+7 < 7 := by omega
      simp [f,later]
  refine ⟨p,hp,?_⟩
  intro i hi j hj
  by_cases ij : i < j
  · rw [adj,if_pos ij]
    exact forward i j ij hj
  by_cases ji : j < i
  · rw [adj,if_neg ij,if_pos ji,forward j i ji hi]
    exact J.symm _ _
  have eq : i = j := by omega
  subst j
  simp [adj,J.loopless]

#print axioms roster
#print axioms encode
end Formal384b.Q13NineMap
