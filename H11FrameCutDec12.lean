module

public import H11LoneCompleteDec12

@[expose] public section

namespace Formal384b.H11SinglePendant
open H11Rank
variable {n : Nat} {G : Graph n} {F : Physical G}

theorem fiveKeepers (A : Frame F) :
    ∃ K ⊆ F.U, K.card = 5 ∧ ∀ x ∈ F.U, x ∉ K → Guards G F.s K x := by
  let H := insert F.s F.U
  let J := induced G H
  let pins : Fin n → Option Bool := fun _ => none
  have seed : RespectsPins pins (fun _ => false) := by
    intro x b h
    simp [pins] at h
  obtain ⟨c,hc,maximal⟩ := exists_max_two_colors (RespectsPins pins)
    (J.cutScore (mark F.U)) _ seed
  have side : ∃ b : Bool, (F.U.filter (fun x => c x = b)).card ≤ 5 := by
    have eq := Finset.card_filter_add_card_filter_not (s := F.U) (fun x => c x = true)
    have alt : F.U.filter (fun x => ¬ c x = true) = F.U.filter (fun x => c x = false) := by
      ext x
      cases h : c x <;> simp [h]
    rw [alt,F.ten] at eq
    by_cases small : (F.U.filter (fun x => c x = true)).card ≤ 5
    · exact ⟨true,small⟩
    · exact ⟨false,by omega⟩
  obtain ⟨b,small⟩ := side
  obtain ⟨K,keep,sub,five⟩ := Finset.exists_subsuperset_card_eq
    (Finset.filter_subset (fun x => c x = b) F.U) small (by rw [F.ten]; decide)
  refine ⟨K,sub,five,?_⟩
  intro x xu om
  have diff : c x ≠ b := fun eq => om (keep (Finset.mem_filter.mpr ⟨xu,eq⟩))
  have active : mark F.U x = true := by simp [mark,xu]
  have xh : x ∈ H := Finset.mem_insert.mpr (Or.inr xu)
  have flip := graph_cut_balance_at_free J (mark F.U) c pins hc maximal x rfl
  have degree := graph_cut_degree_eq J (mark F.U) c x active
  have guards := graph_cut_guard_eq J (mark F.U) c x active
  have dj : J.degree x = degreeOn G H x := induced_degree G H x xh
  have floor : 3 ≤ degreeOn G H x := internalFloor A x xu
  have count : 2 ≤ cardinal (J.cutGuard (mark F.U) c x) := by omega
  obtain ⟨u,v,uv,gu,gv⟩ := two_vertices_of_cardinal _ count
  have uok := transferCutGuard G F.U K F.s c b keep x diff u gu
  have vok := transferCutGuard G F.U K F.s c b keep x diff v gv
  exact ⟨u,v,uv,uok.1,vok.1,uok.2,vok.2⟩

theorem markedSize (L : Finset (Fin n)) : cardinal (mark L) = L.card := by
  let C := (List.finRange n).filter (mark L)
  change C.length = _
  have nd : C.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have eq : C.toFinset = L := by ext x; simp [C,mark]
  rw [← List.toFinset_card_of_nodup nd,eq]

/-- Another low point y with a guard z outside U, distinct from
the omitted tip, can always be omitted alongside the tip. -/
theorem twoTips (A : Frame F) (y z : Fin n) (yo : y ∉ F.U) (zo : z ∉ F.U)
    (yt : y ≠ F.tip) (ym : y ≠ F.mate) (zt : z ≠ F.tip) (sz : F.s ≠ z)
    (ys : G.adj y F.s = true) (yz : G.adj y z = true) :
    ∃ S : VertexSet n, Omittable G S ∧ cardinal S = 7 ∧ gammaTwo G ≤ n-7 := by
  obtain ⟨K,sub,five,guard⟩ := fiveKeepers A
  let O := insert F.tip (insert y (F.U \ K))
  have yOff : y ∉ F.U \ K := fun h => yo (Finset.mem_sdiff.mp h).1
  have tOff : F.tip ∉ insert y (F.U \ K) := by
    intro h
    rcases Finset.mem_insert.mp h with eq | rem
    · exact yt eq.symm
    · exact F.tipOut (Finset.mem_sdiff.mp rem).1
  have size : O.card = 7 := by
    unfold O
    rw [Finset.card_insert_of_notMem tOff,Finset.card_insert_of_notMem yOff,
      Finset.card_sdiff_of_subset sub,F.ten,five]
  have out (w : Fin n) (wt : w ≠ F.tip) (wy : w ≠ y) (safe : w ∉ F.U ∨ w ∈ K) :
      w ∉ O := by
    intro h
    rcases Finset.mem_insert.mp h with eq | rem
    · exact wt eq
    rcases Finset.mem_insert.mp rem with eq | diff
    · exact wy eq
    · obtain ⟨wu,wk⟩ := Finset.mem_sdiff.mp diff
      exact safe.elim (fun h => h wu) wk
  have hub := out F.s F.hubTip (edgeNe G ys).symm (Or.inl F.hubOut)
  have mate := out F.mate F.mateTip ym.symm (Or.inl F.mateOut)
  have keepZ := out z zt (edgeNe G yz).symm (Or.inl zo)
  have stay (w : Fin n) (hw : w = F.s ∨ w ∈ K) : w ∉ O := by
    rcases hw with rfl | h
    · exact hub
    · exact out w (fun eq => F.tipOut (eq ▸ sub h)) (fun eq => yo (eq ▸ sub h)) (Or.inr h)
  have ok : Omittable G (mark O) := by
    intro v hv
    have h : v ∈ O := by simpa [mark] using hv
    rcases Finset.mem_insert.mp h with eq | rem
    · subst v
      exact ⟨F.s,F.mate,F.distinctGuards,F.tipHubEdge,F.tipMateEdge,
        by simp [mark,hub],by simp [mark,mate]⟩
    rcases Finset.mem_insert.mp rem with eq | rem
    · subst v
      exact ⟨F.s,z,sz,ys,yz,by simp [mark,hub],by simp [mark,keepZ]⟩
    · obtain ⟨vu,vk⟩ := Finset.mem_sdiff.mp rem
      obtain ⟨a,b,ab,va,vb,ha,hb⟩ := guard v vu vk
      exact ⟨a,b,ab,va,vb,by simp [mark,stay a ha],by simp [mark,stay b hb]⟩
  have szO := (markedSize O).trans size
  have co := cardinal_complement (mark O)
  have dom := (omittable_complement_iff G (mark O)).mp ok
  have gm := (gammaTwo_spec G).2 (complement (mark O)) dom
  exact ⟨mark O,ok,szO,by omega⟩

#print axioms fiveKeepers
#print axioms twoTips
end Formal384b.H11SinglePendant
