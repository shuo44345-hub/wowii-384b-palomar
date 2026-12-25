module

public import Q13K7BareRolesDec12

@[expose] public section

namespace Formal384b.K7Bare
open K7PhysicalRank
abbrev V13 := Fin 13

theorem internally_bounded (i : Nat) (hi : i ∈ sites) : i < 7 := by
  simp [sites] at hi
  omega

theorem range_inside : ∀ i : Fin 7, i.val ∈ sites := by decide

theorem buildRoster (G : Graph 13) (a b z v : V13)
    (q : triangleValueCount G = 13) (leaf : G.degree z = 1)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (edges : G.adj v a = true ∧ G.adj v b = true)
    (ear : ∀ u, G.adj v u = true → u = a ∨ u = b)
    (size : (unguarded G a b z v).card = 7) :
    ∃ F : Q13K7ActualMiddle.Roster G, F.a = a ∧ F.b = b ∧ F.z = z ∧ F.v = v ∧
      F.sitesReal = unguarded G a b z v ∧
      ∀ i ∈ sites, G.adj (F.site i) a = false ∧ G.adj (F.site i) b = false := by
  classical
  have neq (u : V13) (hu : G.adj v u = true) : v ≠ u := by
    intro e
    rw [←e,G.loopless] at hu
    exact Bool.noConfusion hu
  have va := neq a edges.1
  have vb := neq b edges.2
  have vz : v ≠ z := by
    intro e
    have deg : G.degree v = 1 := by rw [e,leaf]
    exact ab (unique_of_length_one (l := (List.finRange 13).filter (G.adj v))
      deg (by simp [edges.1]) (by simp [edges.2]))
  let R := unguarded G a b z v
  let e : Fin 7 ≃ ↥R := (Finset.equivFinOfCardEq size).symm
  let site : Nat → V13 := fun i => if h : i < 7 then (e ⟨i,h⟩).val else z
  have siteEq (i : Nat) (hi : i ∈ sites) :
      site i = (e ⟨i,internally_bounded i hi⟩).val := dif_pos (internally_bounded i hi)
  have member (i : Nat) (hi : i ∈ sites) : site i ∈ R := by
    rw [siteEq i hi]
    exact (e _).property
  have props (u : V13) (hu : u ∈ R) :
      u ∉ ({a,b,z} : Finset V13) ∧ u ≠ v ∧ G.adj u a = false ∧ G.adj u b = false :=
    (Finset.mem_filter.mp hu).2
  have off (i : Nat) (hi : i ∈ sites) := (props _ (member i hi)).2.2
  have disj (i : Nat) (hi : i ∈ sites) := (props _ (member i hi)).1
  have inj (i : Nat) (hi : i ∈ sites) (j : Nat) (hj : j ∈ sites) (ne : i ≠ j) :
      site i ≠ site j := by
    intro he
    rw [siteEq i hi,siteEq j hj] at he
    exact ne (congrArg Fin.val (e.injective (Subtype.ext he)))
  have back (u : V13) (hu : u ∈ R) : ∃ i ∈ sites, site i = u := by
    obtain ⟨i,h⟩ := e.surjective ⟨u,hu⟩
    refine ⟨i.val,range_inside i,?_⟩
    rw [siteEq i.val (range_inside i)]
    exact congrArg Subtype.val h
  have positions : sites.toFinset.image site = R := by
    ext u
    rw [Finset.mem_image]
    simp only [List.mem_toFinset]
    exact ⟨fun ⟨i, hi, eq⟩ => eq ▸ member i hi, back u⟩
  let J := ({a,b,z} : Finset V13)
  let T := insert v J
  have vt : v ∉ J := by simp [J,va,vb,vz]
  have jt : J.card = 3 := by simp [J,ab,az,bz]
  have tt : T.card = 4 := by rw [show T = insert v J from rfl,Finset.card_insert_of_notMem vt,jt]
  have dis : Disjoint T R := by
    apply Finset.disjoint_left.mpr
    intro u ut ur
    rcases Finset.mem_insert.mp ut with h | h
    · exact (props _ ur).2.1 h
    · exact (props _ ur).1 h
  have two : ((Finset.univ : Finset V13) \ (T ∪ R)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_union_of_disjoint dis,tt]
    change _ - (4 + (unguarded G a b z v).card) = _
    rw [size]
    simp [V13]
  obtain ⟨x,y,_,xy⟩ := Finset.card_eq_two.mp two
  have external (u : V13) (hu : u ∈ ({x,y} : Finset V13)) :
      u ∉ ({a,b,z} : Finset V13) ∧ u ∉ R := by
    rw [←xy] at hu
    have h := (Finset.mem_sdiff.mp hu).2
    exact ⟨fun j => h (Finset.mem_union_left _ (Finset.mem_insert_of_mem j)),
      fun j => h (Finset.mem_union_right _ j)⟩
  have extX := external x (by simp)
  have extY := external y (by simp)
  have cover (u : V13) :
      u ∈ ({a,b,z} : Finset V13) ∨ u = v ∨ u = x ∨ u = y ∨ ∃ i ∈ sites, site i = u := by
    by_cases h : u ∈ T ∪ R
    · rcases Finset.mem_union.mp h with t | r
      · rcases Finset.mem_insert.mp t with a | b
        · exact .inr (.inl a)
        · exact .inl b
      · exact .inr (.inr (.inr (.inr (back u r))))
    · have pair : u ∈ ({x,y} : Finset V13) := by
        rw [←xy]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
      rcases (show u=x ∨ u=y by simpa using pair) with xp | yp
      · exact .inr (.inr (.inl xp))
      · exact .inr (.inr (.inr (.inl yp)))
  have build (c d : V13) (hc : c ∉ J ∧ c ∉ R) (hd : d ∉ J ∧ d ∉ R)
      (swap : (c=x ∧ d=y) ∨ (c=y ∧ d=x))
      (cok : G.adj c a = true ∧ G.adj c b = true)
      (dok : G.adj d a = true ∨ G.adj d b = true) (dc : G.adj d c = true) :
      ∃ F : Q13K7ActualMiddle.Roster G, F.a = a ∧ F.b = b ∧ F.z = z ∧ F.v = v ∧
        F.sitesReal = unguarded G a b z v ∧
        ∀ i ∈ sites, G.adj (F.site i) a = false ∧ G.adj (F.site i) b = false := by
    have cov (u : V13) : u∈J ∨ u=v ∨ u=c ∨ u=d ∨ ∃ i∈sites,site i=u := by
      rcases swap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact cover u
      · have old := cover u
        rcases old with a | b | d | c | e
        · exact .inl a
        · exact .inr (.inl b)
        · exact .inr (.inr (.inr (.inl d)))
        · exact .inr (.inr (.inl c))
        · exact .inr (.inr (.inr (.inr e)))
    let F : Q13K7ActualMiddle.Roster G :=
      ⟨a,b,z,v,c,d,site,ab,az,bz,hc.1,hd.1,disj,
       fun i hi eq => hc.2 (eq.symm ▸ member i hi),
       fun i hi eq => hd.2 (eq.symm ▸ member i hi),inj,cov,edges,cok,dok,dc⟩
    exact ⟨F,rfl,rfl,rfl,rfl,positions,off⟩
  obtain ⟨adj,roles⟩ := deriveRoles G a b z v x y site q leaf ab vz edges ear off disj
    extX.1 extY.1 cover
  rcases roles with ⟨c,d⟩ | ⟨c,d⟩
  · exact build x y extX extY (.inl ⟨rfl,rfl⟩) c d ((G.symm _ _).trans adj)
  · exact build y x extY extX (.inr ⟨rfl,rfl⟩) c d adj
#print axioms buildRoster
end Formal384b.K7Bare
