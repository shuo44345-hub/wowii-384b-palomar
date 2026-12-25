module

public import H11FrameCompleteDec12

@[expose] public section

/-! Reserve lemma. Keep R, freely color W=H\\R, and omit the
prescribed low sites L. The original finite graph is never relabeled. -/
namespace Formal384b.H11Reserve
open H11Rank H11SinglePendant
variable {n : Nat} {G : Graph n}

def Avoids (G : Graph n) (T : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ a b, a ≠ b ∧ G.adj v a = true ∧ G.adj v b = true ∧ a ∉ T ∧ b ∉ T

theorem restrictOmit (G : Graph n) (S : Finset (Fin n)) (k : Nat) (many : k ≤ S.card)
    (good : ∀ v ∈ S, Avoids G S v) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = k ∧ gammaTwo G ≤ n-k := by
  obtain ⟨L,sub,size⟩ := Finset.exists_subset_card_eq many
  have ok : Omittable G (mark L) := by
    intro v hv
    have vl : v ∈ L := by simpa [mark] using hv
    obtain ⟨a,b,ab,va,vb,ao,bo⟩ := good v (sub vl)
    have al : a ∉ L := fun h => ao (sub h)
    have bl : b ∉ L := fun h => bo (sub h)
    exact ⟨a,b,ab,va,vb,by simp [mark,al],by simp [mark,bl]⟩
  have sz := (markedSize L).trans size
  have co := cardinal_complement (mark L)
  have dom := (omittable_complement_iff G (mark L)).mp ok
  have gm := (gammaTwo_spec G).2 (complement (mark L)) dom
  exact ⟨mark L,ok,sz,by omega⟩

theorem halfCut (G : Graph n) (H W : Finset (Fin n)) (inside : W ⊆ H)
    (high : ∀ v ∈ W, 3 ≤ degreeOn G H v) :
    ∃ O ⊆ W, W.card ≤ 2 * O.card ∧
      ∀ v ∈ O, ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ G.adj v a = true ∧ G.adj v b = true ∧
        a ∉ O ∧ b ∉ O := by
  let J := induced G H
  let pins : Fin n → Option Bool := fun _ => none
  have seed : RespectsPins pins (fun _ => false) := by
    intro x b h
    simp [pins] at h
  obtain ⟨c,hc,maximal⟩ := exists_max_two_colors (RespectsPins pins)
    (J.cutScore (mark W)) _ seed
  have side : ∃ b : Bool, W.card ≤ 2 * (W.filter (fun x => c x = b)).card := by
    have eq := Finset.card_filter_add_card_filter_not (s := W) (fun x => c x = true)
    have alt : W.filter (fun x => ¬ c x = true) = W.filter (fun x => c x = false) := by
      ext x
      cases h : c x <;> simp [h]
    rw [alt] at eq
    by_cases large : W.card ≤ 2 * (W.filter (fun x => c x = true)).card
    · exact ⟨true,large⟩
    · exact ⟨false,by omega⟩
  obtain ⟨b,large⟩ := side
  let O := W.filter (fun x => c x = b)
  refine ⟨O,Finset.filter_subset _ _,large,?_⟩
  intro x xo
  obtain ⟨xw,xb⟩ := Finset.mem_filter.mp xo
  have active : mark W x = true := by simp [mark,xw]
  have flip := graph_cut_balance_at_free J (mark W) c pins hc maximal x rfl
  have degree := graph_cut_degree_eq J (mark W) c x active
  have guards := graph_cut_guard_eq J (mark W) c x active
  have dj : J.degree x = degreeOn G H x := induced_degree G H x (inside xw)
  have floor := high x xw
  have count : 2 ≤ cardinal (J.cutGuard (mark W) c x) := by omega
  have lift (y : Fin n) (gy : J.cutGuard (mark W) c x y = true) :
      y ∈ H ∧ G.adj x y = true ∧ y ∉ O := by
    obtain ⟨edge,side⟩ := Bool.and_eq_true_iff.mp gy
    change (if x ∈ H ∧ y ∈ H then G.adj x y else false) = true at edge
    split at edge
    · rename_i inH
      refine ⟨inH.2,edge,?_⟩
      intro yo
      obtain ⟨yw,yb⟩ := Finset.mem_filter.mp yo
      simp [colorClass,mark,yw,yb,xb] at side
    · contradiction
  obtain ⟨u,v,uv,gu,gv⟩ := two_vertices_of_cardinal _ count
  obtain ⟨uh,xu,uo⟩ := lift u gu
  obtain ⟨vh,xv,vo⟩ := lift v gv
  exact ⟨u,uh,v,vh,uv,xu,xv,uo,vo⟩

theorem withReserve (G : Graph n) (H W L : Finset (Fin n)) (inside : W ⊆ H)
    (apart : Disjoint L H) (high : ∀ v ∈ W, 3 ≤ degreeOn G H v)
    (guard : ∀ v ∈ L, Avoids G (L ∪ W) v) (k : Nat)
    (reserve : 2 * k ≤ 2 * L.card + W.card + 1) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = k ∧ gammaTwo G ≤ n-k := by
  obtain ⟨O,ow,size,ok⟩ := halfCut G H W inside high
  have dis : Disjoint L O := Finset.disjoint_left.mpr
    (fun _ l o => Finset.disjoint_left.mp apart l (inside (ow o)))
  have enough : k ≤ (L ∪ O).card := by rw [Finset.card_union_of_disjoint dis]; omega
  apply restrictOmit G (L ∪ O) k enough
  intro t ht
  rcases Finset.mem_union.mp ht with l | o
  · obtain ⟨a,b,ab,ta,tb,ao,bo⟩ := guard t l
    have sub : L ∪ O ⊆ L ∪ W := Finset.union_subset_union (Finset.Subset.refl _) ow
    exact ⟨a,b,ab,ta,tb,fun h => ao (sub h),fun h => bo (sub h)⟩
  · obtain ⟨a,ah,b,bh,ab,ta,tb,ao,bo⟩ := ok t o
    have kept (x : Fin n) (xh : x ∈ H) (xo : x ∉ O) : x ∉ L ∪ O :=
      fun h => (Finset.mem_union.mp h).elim (fun l => Finset.disjoint_left.mp apart l xh) xo
    exact ⟨a,b,ab,ta,tb,kept a ah ao,kept b bh bo⟩

theorem actualReserve (G : Graph n) (q : triangleValueCount G = 13) (h : G.highCount = 11)
    (R L : Finset (Fin n)) (roots : R ⊆ actualHigh G) (apart : Disjoint L (actualHigh G))
    (support : ∀ v ∈ actualHigh G \ R, Supported G (actualHigh G) v)
    (guard : ∀ v ∈ L, Avoids G (L ∪ (actualHigh G \ R)) v)
    (slack : R.card + 2 ≤ 2 * L.card) :
    ∃ T : VertexSet n, Omittable G T ∧ cardinal T = 7 ∧ gammaTwo G ≤ n-7 := by
  have size := (actualHighCard G).trans h
  have sat := separation G (actualHigh G) (by omega) (by
    intro v hv
    rw [memHigh] at hv
    omega)
  have high (v : Fin n) (hv : v ∈ actualHigh G \ R) : 3 ≤ degreeOn G (actualHigh G) v := by
    have vh := (Finset.mem_sdiff.mp hv).1
    have low := sat.2 v vh
    have cap := degreeProduct G (actualHigh G) v vh (support v hv)
    by_contra small
    have bound := Nat.mul_le_mul (show degreeOn G (actualHigh G) v ≤ 2 by omega)
      (show degreeOn G (actualHigh G) v - 1 ≤ 1 by omega)
    omega
  apply withReserve G _ _ _ Finset.sdiff_subset apart high guard 7
  rw [Finset.card_sdiff_of_subset roots,size]
  omega

#print axioms halfCut
#print axioms actualReserve
end Formal384b.H11Reserve
