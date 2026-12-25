module

public import HAnyAlign

@[expose] public section

namespace Formal384b.HubFork
open H11Rank (degreeOn induced induced_degree)
open EdgeSplit (Cross Two)
open HubPath (Success successOfOmission markCard)
variable {n : Nat} {G : Graph n} {x y : Fin n} {H : Finset (Fin n)}

private theorem flip {a b : Bool} (diff : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact False.elim (diff rfl)

/-- What remains to transport the port pattern to the original graph.
    No vertex outside W other than s is allowed as a guard for W. -/
structure Intake (L : Layout G) (H : Finset (Fin n)) (x y : Fin n) : Prop where
  so : L.s ∉ L.W
  cover : H = insert L.s (insert x (insert y L.W))
  count : L.W.card + 3 = H.card
  sx : G.adj L.s x = true
  sy : G.adj L.s y = true
  xp : G.adj x L.p = true
  xq : G.adj x L.q = true
  yr : G.adj y L.r = true
  yt : G.adj y L.t = true
  floor : ∀ v ∈ L.W, v ≠ L.p → v ≠ L.q → v ≠ L.r → v ≠ L.t →
    3 ≤ degreeOn G (insert L.s L.W) v

namespace Intake
variable {L : Layout G}

theorem coloring (I : Intake L H x y) :
    ∃ c : VertexSet n, c L.p ≠ c L.q ∧ c L.r ≠ c L.t ∧ ∀ v ∈ L.W, Ready G L.s L.W c v := by
  obtain ⟨S,sw,f,ps,qs,rs,ts,pq,rt,ready⟩ := L.pin
  let J := insert L.s L.W
  let B := induced G J
  let active : VertexSet n := fun i => decide (i ∈ L.W)
  let pin (i) := if i ∈ S then some (f i) else none
  have act (i) (iw : i ∈ L.W) : active i = true := by simp [active,iw]
  have big (i) (ai : active i = true) (free : pin i = none) : 3 ≤ B.degree i := by
    have iw : i ∈ L.W := of_decide_eq_true ai
    have outside (v) (vs : v ∈ S) : i ≠ v := by
      intro eq
      subst i
      simp [pin,vs] at free
    rw [induced_degree G J i (Finset.mem_insert_of_mem iw)]
    exact I.floor i iw (outside _ ps) (outside _ qs) (outside _ rs) (outside _ ts)
  have good (i) (k : Bool) (_ : active i = true) (h : pin i = some k) :
      ∃ v w, v ≠ w ∧ B.adj i v = true ∧ B.adj i w = true ∧
        (active v = false ∨ pin v = some (!k)) ∧ (active w = false ∨ pin w = some (!k)) := by
    have is' : i ∈ S := by
      by_contra out
      simp [pin,out] at h
    have eq : f i = k := by simpa [pin,is'] using h
    have edge (j) (hit : Cross G S f i j) : B.adj i j = true := by
      simp [B,J,induced,sw is',sw hit.1,hit.2.1]
    have opp (j) (hit : Cross G S f i j) : pin j = some (!k) := by
      rw [← eq]
      simp [pin,hit.1,flip hit.2.2]
    rcases ready _ is' with ⟨v,w,ne,a,b⟩|⟨mark,v,a⟩
    · exact ⟨v,w,ne,edge _ a,edge _ b,Or.inr (opp _ a),Or.inr (opp _ b)⟩
    have si : B.adj i L.s = true := by simp [B,J,induced,sw is',G.symm i L.s,mark]
    exact ⟨v,L.s,fun e => I.so (e ▸ sw a.1),edge _ a,si,Or.inr (opp _ a),
      Or.inl (by simp [active,I.so])⟩
  obtain ⟨c,fixed,all⟩ := pinned_maxcut_completion B active pin big good
  have same (i) (h : i ∈ S) : c i = f i := fixed i (f i) (by simp [pin,h])
  refine ⟨c,by rw [same _ ps,same _ qs]; exact pq,by rw [same _ rs,same _ ts]; exact rt,?_⟩
  intro i iw
  have decode (j) (h : B.cutGuard active c i j = true) :
      (j = L.s ∧ G.adj L.s i = true) ∨ Cross G L.W c i j := by
    obtain ⟨e,off⟩ := Bool.and_eq_true_iff.mp h
    by_cases js : j = L.s
    · subst j
      left
      exact ⟨rfl,by simpa [B,J,induced,iw,G.symm i L.s] using e⟩
    have jw : j ∈ L.W := by
      by_contra out
      simp [B,J,induced,out,js] at e
    refine Or.inr ⟨jw,by simpa [B,J,induced,iw,jw] using e,?_⟩
    intro eq
    simp [colorClass,act j jw,eq] at off
  obtain ⟨v,w,ne,hv,hw⟩ := all i (act _ iw)
  rcases decode _ hv with ⟨vs,mi⟩|cv <;> rcases decode _ hw with ⟨ws,mj⟩|cw
  · exact False.elim (ne (vs.trans ws.symm))
  · exact Or.inr ⟨mi,w,cw⟩
  · exact Or.inr ⟨mj,v,cv⟩
  exact Or.inl ⟨v,w,ne,cv,cw⟩

/-- Keep s and the smaller side of W. Each cubic sees s and a
    retained port. Thus even the doubled count of the retained set
    is strictly smaller than the high order. -/
theorem keep (I : Intake L H x y) :
    ∃ D ⊆ H, 2 * D.card + 1 ≤ H.card ∧ HubPath.Guards G H D := by
  obtain ⟨c,pq,rt,live⟩ := I.coloring
  have small : ∃ k, 2 * (L.W.filter (fun i => c i = k)).card ≤ L.W.card := by
    have eq := Finset.card_filter_add_card_filter_not (s := L.W) (fun i => c i = true)
    have inv : (L.W.filter (fun i => ¬ c i = true)) =
        (L.W.filter (fun i => c i = false)) := by
      ext i
      cases h : c i <;> simp [h]
    rw [inv] at eq
    by_cases ok : 2 * (L.W.filter (fun i => c i = true)).card ≤ L.W.card
    · exact ⟨true,ok⟩
    exact ⟨false,by omega⟩
  obtain ⟨k,sm⟩ := small
  let A := L.W.filter (fun i => c i = k)
  let D := insert L.s A
  have aw : A ⊆ L.W := Finset.filter_subset _ _
  have sd : L.s ∈ D := Finset.mem_insert_self _ _
  have put (i) (iw : i ∈ L.W) (eq : c i = k) : i ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨iw,eq⟩)
  have withS (i) (si : G.adj L.s i = true) (j) (jw : j ∈ L.W)
      (ij : G.adj i j = true) (cj : c j = k) : 2 ≤ degreeOn G D i :=
    Finset.one_lt_card.mpr ⟨j,Finset.mem_filter.mpr ⟨put _ jw cj,ij⟩,
      L.s,Finset.mem_filter.mpr ⟨sd,(G.symm _ _).trans si⟩,fun e => I.so (e ▸ jw)⟩
  have pair (i) (si : G.adj L.s i = true) (a b) (aw' : a ∈ L.W) (bw : b ∈ L.W)
      (ia : G.adj i a = true) (ib : G.adj i b = true) (ne : c a ≠ c b) : 2 ≤ degreeOn G D i := by
    by_cases h : c a = k
    · exact withS i si a aw' ia h
    exact withS i si b bw ib ((flip ne).trans (flip h).symm)
  refine ⟨D,?_,?_,?_⟩
  · rw [I.cover]
    exact Finset.insert_subset (Finset.mem_insert_self _ _)
      (aw.trans (((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans
        (Finset.subset_insert _ _)))
  · have count : D.card = A.card + 1 :=
      Finset.card_insert_of_notMem (fun h => I.so (aw h))
    have size := I.count
    change 2 * A.card ≤ _ at sm
    omega
  intro i ih off
  rw [I.cover] at ih
  rcases Finset.mem_insert.mp ih with e|h
  · exact False.elim (off (e.symm ▸ sd))
  rcases Finset.mem_insert.mp h with e|h
  · subst i; exact pair _ I.sx _ _ L.pw L.qw I.xp I.xq pq
  rcases Finset.mem_insert.mp h with e|iw
  · subst i; exact pair _ I.sy _ _ L.rw L.tw I.yr I.yt rt
  have miss : c i ≠ k := fun e => off (put _ iw e)
  have side (j) (h : Cross G L.W c i j) : c j = k := (flip h.2.2).trans (flip miss).symm
  rcases live i iw with ⟨a,b,ne,ca,cb⟩|⟨mark,v,cv⟩
  · exact Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨put _ ca.1 (side _ ca),ca.2.1⟩,
      b,Finset.mem_filter.mpr ⟨put _ cb.1 (side _ cb),cb.2.1⟩,ne⟩
  exact withS i mark v cv.1 cv.2.1 (side _ cv)

theorem success (I : Intake L H x y) (q : triangleValueCount G ≤ H.card+1) :
    Success G H.card := by
  obtain ⟨D,sub,sm,paid⟩ := I.keep
  obtain ⟨B,db,bh,bc⟩ := Finset.exists_subsuperset_card_eq sub
    (show D.card ≤ (H.card-1)/2 by omega) (by omega)
  let O : VertexSet n := fun i => decide (i ∈ H \ B)
  have size : cardinal O = (H.card+2)/2 := by
    rw [markCard,Finset.card_sdiff_of_subset bh,bc]
    omega
  refine successOfOmission G H.card q O ?_ size
  intro i hi
  obtain ⟨ih,ib⟩ := Finset.mem_sdiff.mp (show i ∈ H \ B from of_decide_eq_true hi)
  have high : 1 < (H12Two.neigh G i D).card := paid i ih (fun h => ib (db h))
  obtain ⟨v,hv,w,hw,ne⟩ := Finset.one_lt_card.mp high
  obtain ⟨vd,iv⟩ := Finset.mem_filter.mp hv
  obtain ⟨wd,iw⟩ := Finset.mem_filter.mp hw
  exact ⟨v,w,ne,iv,iw,by simp [O,db vd],by simp [O,db wd]⟩

#print axioms Formal384b.HubFork.Intake.coloring
#print axioms Formal384b.HubFork.Intake.keep
#print axioms Formal384b.HubFork.Intake.success
end Intake
end Formal384b.HubFork
