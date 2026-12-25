module

public import H11LinkSixDec12

@[expose] public section

namespace Formal384b.H11SinglePendant.Link
open H11Rank Cycle
variable {n : Nat} {G : Graph n} {W V : Nodes n}

structure Sparse (G : Graph n) (W : Nodes n) : Prop where
  no : ¬ Hex G W
  noFour : ∀ C : Nodes n, C ⊆ W → C.card = 4 → ¬ Complete G C

namespace Sparse

variable (A : Sparse G W)

theorem restrict (sub : V ⊆ W) (A : Sparse G W) : Sparse G V := by
  constructor
  · rintro ⟨a,b,c,d,e,f,inV,six,tot⟩
    exact A.no ⟨a,b,c,d,e,f,Finset.Subset.trans inV sub,six,tot⟩
  · exact fun C h => A.noFour C (Finset.Subset.trans h sub)

theorem four (A : Sparse G W) (size : W.card = 4) : edgeCount G W ≤ 5 := by
  by_contra dense
  exact A.noFour W (Finset.Subset.refl _) size (completeOfFull G W (by rw [size]; omega))

theorem five (A : Sparse G W) (size : W.card = 5) : edgeCount G W ≤ 8 := by
  by_contra dense
  have lower (x : Fin n) (hx : x ∈ W) : 4 ≤ degreeOn G W x := by
    have cap := (A.restrict (Finset.erase_subset x W)).four
      (by rw [Finset.card_erase_of_mem hx,size])
    have eq := edgeErase G W x hx
    omega
  have tot := Finset.sum_le_sum lower
  rw [constantCount,twiceEdges,size] at tot
  have whole := completeOfFull G W (by rw [size]; omega)
  obtain ⟨C,sub,hc⟩ := Finset.exists_subset_card_eq (show 4 ≤ W.card by omega)
  exact A.noFour C sub hc (fun x hx y hy xy => whole x (sub hx) y (sub hy) xy)

theorem six (A : Sparse G W) (size : W.card = 6) : edgeCount G W ≤ 9 := by
  obtain ⟨x,xw,low⟩ := sixLow G W size A.no
  have card5 : (W.erase x).card = 5 := by rw [Finset.card_erase_of_mem xw,size]
  have upper := (A.restrict (Finset.erase_subset x W)).five card5
  have eq := edgeErase G W x xw
  by_contra high
  have d := degreeErase G W x x xw
  rw [bitOff _ _ _ (show G.adj x x ≠ true by simp [G.loopless])] at d
  obtain ⟨p,q,pw,qw,pq,xp,xq⟩ := twoNeighbors G (W.erase x) x (by omega)
  obtain ⟨_,C,sub,four,_,_,cl⟩ := tightFive G _ card5 x p q (Finset.notMem_erase _ _) pw qw pq xp xq
    (by rw [Finset.insert_erase xw]; exact A.no) (by omega)
  exact A.noFour C (Finset.Subset.trans sub (Finset.erase_subset x W)) four cl

theorem lowNeighbor (A : Sparse G W) (size : W.card = 7) (high : 12 ≤ edgeCount G W)
    (y : Fin n) (yw : y ∈ W) :
    ∃ x ∈ W, G.adj x y = true ∧ degreeOn G W x = 3 := by
  have card6 : (W.erase y).card = 6 := by rw [Finset.card_erase_of_mem yw,size]
  obtain ⟨x,hx,small⟩ := sixLow G _ card6 (A.restrict (Finset.erase_subset y W)).no
  have xw := (Finset.mem_erase.mp hx).2
  have cap := (A.restrict (Finset.erase_subset x W)).six
    (by rw [Finset.card_erase_of_mem xw,size])
  have eq := edgeErase G W x xw
  have bound := degreeErase G W x y yw
  have one := bitLe G x y
  refine ⟨x,xw,?_,by omega⟩
  by_contra off
  rw [bitOff _ _ _ off] at bound
  omega

theorem adjacentLow (A : Sparse G W) (size : W.card = 7) (high : 12 ≤ edgeCount G W) :
    ∃ x y : Fin n, ∃ T : Nodes n, W = insert x (insert y T) ∧ x ∉ T ∧ y ∉ T ∧
      G.adj x y = true ∧ degreeOn G T x = 2 ∧ degreeOn G T y = 2 ∧
      T.card = 5 ∧ 7 ≤ edgeCount G T := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨y,hy,_,dy⟩ := A.lowNeighbor size high z hz
  obtain ⟨x,hx,xy,dx⟩ := A.lowNeighbor size high y hy
  let U := W.erase x
  let T := U.erase y
  have yu : y ∈ U := Finset.mem_erase.mpr ⟨(edgeNe G xy).symm,hy⟩
  have rep : W = insert x (insert y T) := by
    unfold T
    rw [Finset.insert_erase yu]
    exact (Finset.insert_erase hx).symm
  have xo : x ∉ T := fun h => Finset.notMem_erase x W (Finset.mem_erase.mp h).2
  have yo : y ∉ T := Finset.notMem_erase _ _
  have card : T.card = 5 := by
    unfold T
    rw [Finset.card_erase_of_mem yu]
    unfold U
    rw [Finset.card_erase_of_mem hx,size]
  have dxU : degreeOn G U x = 3 := by
    have d := degreeErase G W x x hx
    rw [bitOff _ _ _ (show G.adj x x ≠ true by simp [G.loopless])] at d
    unfold U
    omega
  have dyU : degreeOn G U y = 2 := by
    have d := degreeErase G W y x hx
    rw [bitRev G y x,bitBy _ _ _ xy] at d
    unfold U
    omega
  have xt := degreeErase G U x y yu
  have yt := degreeErase G U y y yu
  rw [bitBy _ _ _ xy] at xt
  rw [bitOff _ _ _ (show G.adj y y ≠ true by simp [G.loopless])] at yt
  have top : edgeCount G W = edgeCount G U + degreeOn G W x := edgeErase G W x hx
  have mid : edgeCount G U = edgeCount G T + degreeOn G U y := edgeErase G U y yu
  exact ⟨x,y,T,rep,xo,yo,xy,by unfold T; omega,by unfold T; omega,card,by omega⟩

#print axioms six
#print axioms adjacentLow
end Sparse
end Formal384b.H11SinglePendant.Link
