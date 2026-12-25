module

public import H11EightCutDec12
public import H11NativeLonePairDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank H11TwoAnchorCoverage

variable {n : Nat} {G : Graph n} {F : Physical G}

/-- When z has internal degree three, its own rank consumes one of
the few values still available to the low-degree requests. -/
theorem capacityWithZ (A : Frame F) (W Y : Finset (Fin n)) (sub : Y ⊆ F.U)
    (single : SingleRows F W Y) (z : Fin n) (zu : z ∈ F.U) (out : z ∉ Y)
    (d t : Nat) (lim : d * (d - 1) ≤ 2 * (t + 1))
    (dz : degreeOn G (insert F.s F.U) z ≤ d)
    (rows : ∀ x ∈ Y, degreeOn G W x + 1 ≤ d) : Y.card + 1 ≤ t := by
  obtain ⟨inj,lb,prod⟩ := rankFacts A
  have ext : insert z Y ⊆ F.U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq | h
    · exact eq.symm ▸ zu
    · exact sub h
  rw [← Finset.card_insert_of_notMem out]
  apply rankCapacity G F.U (insert z Y) t inj lb ext
  intro x hx
  have bound : degreeOn G (insert F.s F.U) x ≤ d := by
    rcases Finset.mem_insert.mp hx with eq | mem
    · exact eq.symm ▸ dz
    · exact (singleDegree G _ _ x (single x mem)).trans (rows x mem)
  have p := prod x (ext hx)
  have up := Nat.mul_le_mul bound (Nat.sub_le_sub_right bound 1)
  omega

theorem actualPairOfOneMiss (A : Frame F) (W X : Finset (Fin n))
    (eight : W.card = 8) (inU : W ⊆ F.U) (sub : X ⊆ W) (single : SingleRows F W X)
    (z : Fin n) (zu : z ∈ F.U) (out : z ∉ W)
    (space : ∀ y ∈ insert F.s F.U, G.adj z y = true → y ∈ W \ X) :
    ∃ B ⊆ W, B.card = 2 ∧ ∀ x ∈ X, Hits G.adj x B := by
  have xu : X ⊆ F.U := fun _ hx => inU (sub hx)
  obtain ⟨floorK,a2,b5⟩ := requestBounds A W X xu single
  have cap : degreeOn G (insert F.s F.U) z ≤ W.card - X.card := by
    rw [← Finset.card_sdiff_of_subset sub]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨mem,edge⟩ := Finset.mem_filter.mp hy
    exact space y mem edge
  have floorZ := internalFloor A z zu
  have bm := Finset.card_filter_le X (fun x => degreeOn G W x ≤ 3)
  by_cases d3 : degreeOn G (insert F.s F.U) z = 3
  · have a1 := capacityWithZ A W (X.filter (fun x => degreeOn G W x = 2))
      (fun _ hx => xu (Finset.mem_filter.mp hx).1)
      (fun x hx => single x (Finset.mem_filter.mp hx).1) z zu
      (fun hz => out (sub (Finset.mem_filter.mp hz).1)) 3 2 (by decide)
      (by omega) (by intro x hx; have := (Finset.mem_filter.mp hx).2; omega)
    have b4 := capacityWithZ A W (X.filter (fun x => degreeOn G W x ≤ 3))
      (fun _ hx => xu (Finset.mem_filter.mp hx).1)
      (fun x hx => single x (Finset.mem_filter.mp hx).1) z zu
      (fun hz => out (sub (Finset.mem_filter.mp hz).1)) 4 5 (by decide)
      (by omega) (by intro x hx; have := (Finset.mem_filter.mp hx).2; omega)
    exact pairOfCutBudgets G W X eight sub floorK (by omega) (by omega)
  · exact pairOfCutBudgets G W X eight sub floorK (by omega) (by omega)

/-- Unlike a global domination premise this is required only on points
which will actually be omitted. Thus an uncovered point may be kept. -/
theorem originalOfResidualHits (F : Physical G) (f : Fin n) (fu : f ∈ F.U)
    (C : Finset (Fin n)) (cin : C ⊆ F.U) (away : f ∉ C) (three : C.card = 3)
    (dom : ∀ x ∈ F.U, x ≠ f → x ∉ C → G.adj x F.s = true ∨ G.adj x f = true)
    (hit : ∀ x ∈ F.U, x ≠ f → x ∉ C →
      ¬ (G.adj x F.s = true ∧ G.adj x f = true) → ∃ y ∈ C, G.adj x y = true) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  let K := insert f C
  have fk : f ∈ K := Finset.mem_insert_self _ _
  have ck : C ⊆ K := Finset.subset_insert _ _
  have sub : K ⊆ F.U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq | h
    · exact eq.symm ▸ fu
    · exact cin h
  have four : K.card = 4 := by
    unfold K
    rw [Finset.card_insert_of_notMem away,three]
  apply originalOfFourKeepers F K sub four
  intro x hx om
  have xf : x ≠ f := fun eq => om (eq.symm ▸ fk)
  have xc : x ∉ C := fun h => om (ck h)
  have sf : F.s ≠ f := fun eq => F.hubOut (eq.symm ▸ fu)
  by_cases both : G.adj x F.s = true ∧ G.adj x f = true
  · exact ⟨F.s,f,sf,both.1,both.2,Or.inl rfl,Or.inr fk⟩
  · obtain ⟨y,yc,edge⟩ := hit x hx xf xc both
    rcases dom x hx xf xc with xs | xfa
    · exact ⟨F.s,y,fun eq => F.hubOut (eq.symm ▸ cin yc),xs,edge,Or.inl rfl,Or.inr (ck yc)⟩
    · exact ⟨f,y,fun eq => away (eq.symm ▸ yc),xfa,edge,Or.inr fk,Or.inr (ck yc)⟩

theorem originalOfOneMiss (A : Frame F) (f z : Fin n) (fu : f ∈ F.U) (zu : z ∈ F.U)
    (zf : z ≠ f) (miss : ¬ (G.adj z F.s = true ∨ G.adj z f = true))
    (rest : ∀ x ∈ F.U, x ≠ f → x ≠ z → G.adj x F.s = true ∨ G.adj x f = true) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  let W := (F.U.erase f).erase z
  let X := W.filter (fun x => ¬ (G.adj x F.s = true ∧ G.adj x f = true) ∧
    G.adj x z ≠ true)
  have sub : X ⊆ W := Finset.filter_subset _ _
  have inU : W ⊆ F.U := fun _ h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
  have eight : W.card = 8 := by
    unfold W
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨zf,zu⟩),
      Finset.card_erase_of_mem fu,F.ten]
  have out : z ∉ W := Finset.notMem_erase _ _
  have space : ∀ y ∈ insert F.s F.U, G.adj z y = true → y ∈ W \ X := by
    intro y yh edge
    rcases Finset.mem_insert.mp yh with eq | yu
    · exact False.elim (miss (Or.inl (eq ▸ edge)))
    have yf : y ≠ f := fun eq => miss (Or.inr (eq ▸ edge))
    have yz : y ≠ z := (edgeNe G edge).symm
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨yz,Finset.mem_erase.mpr ⟨yf,yu⟩⟩,
      fun hy => (Finset.mem_filter.mp hy).2.2 ((G.symm y z).trans edge)⟩
  have single : SingleRows F W X := by
    intro x hx
    obtain ⟨xw,one,nz⟩ := Finset.mem_filter.mp hx
    obtain ⟨xz,xr⟩ := Finset.mem_erase.mp xw
    obtain ⟨xf,xu⟩ := Finset.mem_erase.mp xr
    have into (y : Fin n) (yu : y ∈ F.U) (edge : G.adj x y = true) (yf : y ≠ f) :
        y ∈ W := Finset.mem_erase.mpr
      ⟨fun eq => nz (eq ▸ edge),Finset.mem_erase.mpr ⟨yf,yu⟩⟩
    rcases rest x xu xf xz with xs | xfa
    · refine ⟨F.s,?_⟩
      intro y yh edge
      rcases Finset.mem_insert.mp yh with he | yu
      · exact Or.inl he
      · exact Or.inr (into y yu edge (fun eq => one ⟨xs,eq ▸ edge⟩))
    · refine ⟨f,?_⟩
      intro y yh edge
      rcases Finset.mem_insert.mp yh with he | yu
      · exact False.elim (one ⟨he ▸ edge,xfa⟩)
      · by_cases yf : y = f
        · exact Or.inl yf
        · exact Or.inr (into y yu edge yf)
  obtain ⟨B,bw,two,hit⟩ := actualPairOfOneMiss A W X eight inU sub single z zu out space
  let C := insert z B
  have cin : C ⊆ F.U := by
    intro y hy
    rcases Finset.mem_insert.mp hy with eq | h
    · exact eq.symm ▸ zu
    · exact inU (bw h)
  have away : f ∉ C := by
    intro hf
    rcases Finset.mem_insert.mp hf with eq | h
    · exact zf eq.symm
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (bw h)).2).1 rfl
  have three : C.card = 3 := by
    unfold C
    rw [Finset.card_insert_of_notMem (show z ∉ B from fun h => out (bw h)),two]
  have other (x : Fin n) (xc : x ∉ C) : x ≠ z :=
    fun eq => xc (Finset.mem_insert.mpr (Or.inl eq))
  apply originalOfResidualHits F f fu C cin away three
  · exact fun x xu xf xc => rest x xu xf (other x xc)
  · intro x xu xf xc one
    by_cases xz : G.adj x z = true
    · exact ⟨z,Finset.mem_insert_self _ _,xz⟩
    have xw : x ∈ W := Finset.mem_erase.mpr ⟨other x xc,Finset.mem_erase.mpr ⟨xf,xu⟩⟩
    have bc : B ⊆ C := Finset.subset_insert _ _
    rcases hit x (Finset.mem_filter.mpr ⟨xw,one,xz⟩) with xb | ⟨y,yb,edge⟩
    · exact False.elim (xc (bc xb))
    · exact ⟨y,bc yb,edge⟩

def missed (F : Physical G) (f : Fin n) : Finset (Fin n) :=
  (F.U.erase f).filter (fun x => ¬ (G.adj x F.s = true ∨ G.adj x f = true))

theorem originalOfAtMostOneMiss (A : Frame F) (f : Fin n) (fu : f ∈ F.U)
    (few : (missed F f).card ≤ 1) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n - 7 := by
  by_cases someMiss : ∃ z, z ∈ missed F f
  · obtain ⟨z,hz⟩ := someMiss
    obtain ⟨zr,miss⟩ := Finset.mem_filter.mp hz
    obtain ⟨zf,zu⟩ := Finset.mem_erase.mp zr
    apply originalOfOneMiss A f z fu zu zf miss
    intro x xu xf xz
    by_contra bad
    exact xz (Finset.card_le_one.mp few x
      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨xf,xu⟩,bad⟩) z hz)
  · apply originalOfDominatingPair A f fu
    intro x xu xf
    by_contra bad
    exact someMiss ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨xf,xu⟩,bad⟩⟩

theorem atMostOneOfDense (F : Physical G) (f : Fin n) (fu : f ∈ F.U)
    (dense : 8 ≤ degreeOn G F.U f) : (missed F f).card ≤ 1 := by
  let N := F.U.filter (fun y => G.adj f y = true)
  have nr : N ⊆ F.U.erase f := by
    intro y hy
    obtain ⟨yu,edge⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨(edgeNe G edge).symm,yu⟩
  have sub : missed F f ⊆ (F.U.erase f) \ N := by
    intro x hx
    obtain ⟨xr,miss⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_sdiff.mpr ⟨xr,?_⟩
    intro hn
    exact miss (Or.inr ((G.symm x f).trans (Finset.mem_filter.mp hn).2))
  have cap := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset nr,Finset.card_erase_of_mem fu,F.ten] at cap
  change 8 ≤ N.card at dense
  omega

theorem nativeDenseFocus (P : LoneTipPair G)
    (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (f : Fin n) (fh : 3 ≤ G.degree f) (off : f ≠ P.hub)
    (dense : 9 ≤ degreeOn G (actualHigh G) f ∨
      (8 ≤ degreeOn G (actualHigh G) f ∧ G.adj f P.hub ≠ true)) :
    (∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  let R := physicalOfLone P h
  have fu : f ∈ R.U := Finset.mem_erase.mpr ⟨off,(memHigh G f).mpr fh⟩
  have splitN (y : Fin n) (yh : y ∈ actualHigh G) : y = P.hub ∨ y ∈ R.U := by
    by_cases eq : y = P.hub
    · exact Or.inl eq
    · exact Or.inr (Finset.mem_erase.mpr ⟨eq,yh⟩)
  have bound : 8 ≤ degreeOn G R.U f := by
    rcases dense with many | ⟨many,unpaid⟩
    · have deg := singleDegree G (actualHigh G) R.U f
        ⟨P.hub,fun y yh _ => splitN y yh⟩
      omega
    · have sub : (actualHigh G).filter (fun y => G.adj f y = true) ⊆
          R.U.filter (fun y => G.adj f y = true) := by
        intro y hy
        obtain ⟨yh,edge⟩ := Finset.mem_filter.mp hy
        rcases splitN y yh with eq | yu
        · exact False.elim (unpaid (eq ▸ edge))
        · exact Finset.mem_filter.mpr ⟨yu,edge⟩
      exact many.trans (Finset.card_le_card sub)
  obtain ⟨S,ok,seven,gm⟩ := originalOfAtMostOneMiss (frameOfLone P q h) f fu
    (atMostOneOfDense R f fu bound)
  exact ⟨⟨S,ok,seven⟩,by rw [q]; exact gm⟩

#print axioms actualPairOfOneMiss
#print axioms originalOfOneMiss
#print axioms originalOfAtMostOneMiss
#print axioms nativeDenseFocus
end Formal384b.H11SinglePendant
