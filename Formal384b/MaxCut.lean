module

public import Formal384b.Definitions
public import Formal384b.TwoColorAlgebra
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! An admissible maximum-cut completion on the actual finite graph.
Inactive vertices are kept in both candidate complements. -/

namespace Formal384b

private theorem listFinMem {n : Nat} (v : Fin n) : v ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨v, rfl⟩

private theorem listFinNodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.finRange_succ, List.nodup_cons]
      constructor
      · intro h
        obtain ⟨v, _, hv⟩ := List.mem_map.mp h
        have he := congrArg Fin.val hv
        simp at he
      · apply List.pairwise_map.mpr
        exact ih.imp fun hne heq => hne (Fin.succ_inj.mp heq)

/-- Count ordered pairs satisfying a Boolean relation, with multiplicity
only from the lists of vertices. -/
private def gridTally {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) : Nat :=
  (xs.map fun a => ys.countP (p a)).sum

private theorem sumMapAdd {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem gridTallyConsLeft {α β : Type} (a : α) (xs : List α)
    (ys : List β) (p : α → β → Bool) :
    gridTally (a :: xs) ys p = ys.countP (p a) + gridTally xs ys p := by
  rfl

private theorem gridTallyConsRight {α β : Type} (b : β) (xs : List α)
    (ys : List β) (p : α → β → Bool) :
    gridTally xs (b :: ys) p =
      gridTally xs ys p + xs.countP (fun a => p a b) := by
  induction xs with
  | nil => simp [gridTally]
  | cons a t ih =>
      simp only [gridTallyConsLeft, List.countP_cons, ih]
      omega

private theorem gridTallyEmptyRight {α β : Type} (xs : List α)
    (p : α → β → Bool) : gridTally xs [] p = 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [gridTallyConsLeft, ih]

private theorem gridTallySwap {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    gridTally xs ys p = gridTally ys xs (fun b a => p a b) := by
  induction xs with
  | nil =>
      rw [gridTallyEmptyRight]
      rfl
  | cons a t ih =>
      rw [gridTallyConsLeft, gridTallyConsRight, ih]
      exact Nat.add_comm _ _

private theorem gridTallyFromPairs {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    ((xs.flatMap fun a => ys.map fun b => (a,b)).filter
      (fun e => p e.1 e.2)).length = gridTally xs ys p := by
  rw [List.filter_flatMap, List.length_flatMap]
  unfold gridTally
  congr 1
  apply List.map_congr_left
  intro a _
  rw [List.filter_map, List.length_map, List.countP_eq_length_filter]
  rfl

private theorem listTallyOrDisjoint {α : Type} (xs : List α) (p q : α → Bool)
    (disjoint : ∀ x ∈ xs, (p x && q x) = false) :
    xs.countP (fun x => p x || q x) = xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons a t ih =>
      have hd := disjoint a List.mem_cons_self
      have ht := ih (fun x hx => disjoint x (List.mem_cons_of_mem a hx))
      simp only [List.countP_cons, ht]
      cases hp : p a <;> cases hq : q a <;>
        simp [hp, hq] at hd ⊢ <;> omega

private theorem gridTallyOrDisjoint {α β : Type} (xs : List α) (ys : List β)
    (p q : α → β → Bool)
    (disjoint : ∀ a ∈ xs, ∀ b ∈ ys, (p a b && q a b) = false) :
    gridTally xs ys (fun a b => p a b || q a b) =
      gridTally xs ys p + gridTally xs ys q := by
  induction xs with
  | nil => simp [gridTally]
  | cons a t ih =>
      have ha := listTallyOrDisjoint ys (p a) (q a) (disjoint a List.mem_cons_self)
      have ht := ih (fun c hc => disjoint c (List.mem_cons_of_mem a hc))
      simp only [gridTallyConsLeft, ha, ht]
      omega

private theorem gridTallyAnchorNone {α β : Type} [DecidableEq α]
    (xs : List α) (ys : List β) (p : α → β → Bool) (u : α)
    (absent : u ∉ xs) :
    gridTally xs ys (fun a b => decide (a = u) && p a b) = 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
      have ha : a ≠ u := fun e => absent (e ▸ List.mem_cons_self)
      have ht : u ∉ t := fun hm => absent (List.mem_cons_of_mem a hm)
      simp [gridTallyConsLeft, ha, ih ht]

private theorem gridTallyAnchorLeft {α β : Type} [DecidableEq α]
    (xs : List α) (ys : List β) (p : α → β → Bool) (u : α)
    (nodup : xs.Nodup) (present : u ∈ xs) :
    gridTally xs ys (fun a b => decide (a = u) && p a b) = ys.countP (p u) := by
  induction xs with
  | nil => simp at present
  | cons a t ih =>
      by_cases ha : a = u
      · subst a
        simp [gridTallyConsLeft, gridTallyAnchorNone t ys p u (List.nodup_cons.mp nodup).1]
      · have hrest : u ∈ t := (List.mem_cons.mp present).resolve_left (Ne.symm ha)
        simp [gridTallyConsLeft, ha, ih (List.nodup_cons.mp nodup).2 hrest]


private theorem gridTallyIncident {n : Nat} (p : Fin n → Fin n → Bool)
    (symm : ∀ a b, p a b = p b a) (diag : ∀ a, p a a = false) (u : Fin n) :
    gridTally (List.finRange n) (List.finRange n)
      (fun a b => (decide (a = u) || decide (b = u)) && p a b) =
      2 * cardinal (p u) := by
  let xs := List.finRange n
  let pL := fun a b => decide (a = u) && p a b
  let pR := fun a b => decide (b = u) && p a b
  have hd : ∀ a ∈ xs, ∀ b ∈ xs, (pL a b && pR a b) = false := by
    intro a _ b _
    by_cases ha : a = u
    · by_cases hb : b = u
      · simp [pL, pR, ha, hb, diag]
      · simp [pL, pR, hb]
    · simp [pL, pR, ha]
  have he : (fun a b => (decide (a = u) || decide (b = u)) && p a b) =
      (fun a b => pL a b || pR a b) := by
    funext a b
    dsimp [pL, pR]
    cases decide (a = u) <;> cases decide (b = u) <;> cases p a b <;>
      rfl
  have hL : gridTally xs xs pL = cardinal (p u) := by
    unfold cardinal
    rw [← List.countP_eq_length_filter]
    exact gridTallyAnchorLeft xs xs p u (listFinNodup n) (listFinMem u)
  have hR : gridTally xs xs pR = cardinal (p u) := by
    rw [gridTallySwap xs xs pR]
    have hEq : (fun a b => pR b a) = pL := by
      funext a b
      simp [pL, pR, symm b a]
    rw [hEq, hL]
  rw [he]
  change gridTally xs xs (fun a b => pL a b || pR a b) = _
  rw [gridTallyOrDisjoint xs xs pL pR hd, hL, hR]
  omega

/-- A color class consists of the active vertices of the specified color. -/
def colorClass (active color : VertexSet n) (b : Bool) : VertexSet n :=
  fun u => active u && (color u == b)

/-- A fixed point of the partial coloring retains the supplied color. -/
def RespectsPins (pins : Fin n → Option Bool) (color : VertexSet n) : Prop :=
  ∀ u b, pins u = some b → color u = b

/-- Usable edges for the cut objective have two active ends. -/
def Graph.activePair (G : Graph n) (active : VertexSet n) (u v : Fin n) : Bool :=
  G.adj u v && active u && active v

def Graph.cutCross (G : Graph n) (active color : VertexSet n) (u v : Fin n) : Bool :=
  G.activePair active u v && !(color u == color v)

def Graph.cutSame (G : Graph n) (active color : VertexSet n) (u v : Fin n) : Bool :=
  G.activePair active u v && (color u == color v)

def Graph.cutNeutral (G : Graph n) (active : VertexSet n) (u v : Fin n) : Bool :=
  G.adj u v && !(active v)

def directedPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v)

/-- A symmetric cut score: each crossing undirected edge is counted twice. -/
def Graph.cutScore (G : Graph n) (active color : VertexSet n) : Nat :=
  ((directedPairs n).filter fun e => G.cutCross active color e.1 e.2).length

def flipColor (color : VertexSet n) (u : Fin n) : VertexSet n :=
  fun x => if x = u then !(color x) else color x

private theorem flipColor_respectsPins {pins : Fin n → Option Bool}
    {color : VertexSet n} {u : Fin n} (h : RespectsPins pins color)
    (free : pins u = none) : RespectsPins pins (flipColor color u) := by
  intro a b hpin
  by_cases ha : a = u
  · subst a
    rw [free] at hpin
    contradiction
  · simp [flipColor, ha, h a b hpin]

private theorem cutCross_symm (G : Graph n) (active color : VertexSet n) :
    ∀ a b, G.cutCross active color a b = G.cutCross active color b a := by
  intro a b
  unfold Graph.cutCross Graph.activePair
  rw [G.symm a b]
  cases G.adj b a <;> cases active a <;> cases active b <;> cases color a <;> cases color b <;> rfl

private theorem cutSame_symm (G : Graph n) (active color : VertexSet n) :
    ∀ a b, G.cutSame active color a b = G.cutSame active color b a := by
  intro a b
  unfold Graph.cutSame Graph.activePair
  rw [G.symm a b]
  cases G.adj b a <;> cases active a <;> cases active b <;> cases color a <;> cases color b <;> rfl

private theorem cutCross_diag (G : Graph n) (active color : VertexSet n) :
    ∀ a, G.cutCross active color a a = false := by
  intro a
  simp [Graph.cutCross, Graph.activePair, G.loopless]

private theorem cutSame_diag (G : Graph n) (active color : VertexSet n) :
    ∀ a, G.cutSame active color a a = false := by
  intro a
  simp [Graph.cutSame, Graph.activePair, G.loopless]

private def incident {n : Nat} (u a b : Fin n) : Bool :=
  decide (a = u) || decide (b = u)

private theorem flipCutAt (G : Graph n) (active color : VertexSet n) (u a b : Fin n) :
    G.cutCross active (flipColor color u) a b =
      (if incident u a b && G.activePair active a b
        then !(G.cutCross active color a b) else G.cutCross active color a b) := by
  by_cases ha : a = u
  · subst a
    by_cases hb : b = u
    · subst b
      simp [Graph.cutCross, Graph.activePair, G.loopless]
    · cases h : G.activePair active u b <;>
        cases hc : color u <;> cases hd : color b <;>
        simp [Graph.cutCross, incident, flipColor, hb, h, hc, hd]
  · by_cases hb : b = u
    · subst b
      cases h : G.activePair active a u <;>
        cases hc : color a <;> cases hd : color u <;>
        simp [Graph.cutCross, incident, flipColor, ha, h, hc, hd]
    · simp [Graph.cutCross, incident, flipColor, ha, hb]

private theorem incidentFormerCross (G : Graph n) (active color : VertexSet n)
    (u a b : Fin n) :
    ((incident u a b && G.activePair active a b) && G.cutCross active color a b) =
      (incident u a b && G.cutCross active color a b) := by
  unfold Graph.cutCross
  cases incident u a b <;> cases G.activePair active a b <;>
    cases color a <;> cases color b <;> rfl

private theorem incidentFormerSame (G : Graph n) (active color : VertexSet n)
    (u a b : Fin n) :
    ((incident u a b && G.activePair active a b) && !(G.cutCross active color a b)) =
      (incident u a b && G.cutSame active color a b) := by
  unfold Graph.cutCross Graph.cutSame
  cases incident u a b <;> cases G.activePair active a b <;>
    cases color a <;> cases color b <;> rfl

/-- An actual maximum cut between active colors has at least as many
opposite-color as same-color active neighbors at each free vertex. -/
theorem graph_cut_balance_at_free (G : Graph n) (active color : VertexSet n)
    (pins : Fin n → Option Bool) (hcolor : RespectsPins pins color)
    (hmax : ∀ b, RespectsPins pins b → G.cutScore active b ≤ G.cutScore active color)
    (u : Fin n) (free : pins u = none) :
    cardinal (G.cutSame active color u) ≤ cardinal (G.cutCross active color u) := by
  let selected := fun e : Fin n × Fin n => incident u e.1 e.2 && G.activePair active e.1 e.2
  let before := fun e : Fin n × Fin n => G.cutCross active color e.1 e.2
  let after := fun e : Fin n × Fin n => G.cutCross active (flipColor color u) e.1 e.2
  have h := flip_count_nonimproving (directedPairs n) before after selected
    (fun e _ => flipCutAt G active color u e.1 e.2)
    (hmax _ (flipColor_respectsPins hcolor free))
  have hx : (fun e => selected e && !(before e)) =
      (fun e => incident u e.1 e.2 && G.cutSame active color e.1 e.2) := by
    funext e
    exact incidentFormerSame G active color u e.1 e.2
  have hy : (fun e => selected e && before e) =
      (fun e => incident u e.1 e.2 && G.cutCross active color e.1 e.2) := by
    funext e
    exact incidentFormerCross G active color u e.1 e.2
  rw [hx, hy] at h
  unfold directedPairs at h
  rw [gridTallyFromPairs (List.finRange n) (List.finRange n)
      (fun a b => incident u a b && G.cutSame active color a b),
    gridTallyFromPairs (List.finRange n) (List.finRange n)
      (fun a b => incident u a b && G.cutCross active color a b)] at h
  unfold incident at h
  rw [gridTallyIncident _ (cutSame_symm G active color) (cutSame_diag G active color),
    gridTallyIncident _ (cutCross_symm G active color) (cutCross_diag G active color)] at h
  omega



private theorem cardOrDisjoint {n : Nat} (p q : VertexSet n)
    (disjoint : ∀ v, (p v && q v) = false) :
    cardinal (fun v => p v || q v) = cardinal p + cardinal q := by
  simpa [cardinal, List.countP_eq_length_filter] using
    listTallyOrDisjoint (List.finRange n) p q (fun v _ => disjoint v)

/-- A neighbor is retained when it is inactive or of the opposite color. -/
def Graph.cutGuard (G : Graph n) (active color : VertexSet n) (u v : Fin n) : Bool :=
  G.adj u v && !(colorClass active color (color u) v)

theorem graph_cut_degree_eq (G : Graph n) (active color : VertexSet n)
    (u : Fin n) (hu : active u = true) :
    G.degree u =
      cardinal (G.cutCross active color u) + cardinal (G.cutSame active color u) +
        cardinal (G.cutNeutral active u) := by
  have ca : G.adj u =
      (fun v => (G.cutCross active color u v || G.cutSame active color u v) ||
        G.cutNeutral active u v) := by
    funext v
    unfold Graph.cutCross Graph.cutSame Graph.cutNeutral Graph.activePair
    rw [hu]
    cases G.adj u v <;> cases active v <;> cases color u <;> cases color v <;> rfl
  have hd : ∀ v,
      ((G.cutCross active color u v || G.cutSame active color u v) &&
        G.cutNeutral active u v) = false := by
    intro v
    unfold Graph.cutCross Graph.cutSame Graph.cutNeutral Graph.activePair
    rw [hu]
    cases G.adj u v <;> cases active v <;> cases color u <;> cases color v <;> rfl
  have he : ∀ v,
      (G.cutCross active color u v && G.cutSame active color u v) = false := by
    intro v
    unfold Graph.cutCross Graph.cutSame
    cases G.activePair active u v <;> cases color u <;> cases color v <;> rfl
  unfold Graph.degree
  rw [ca, cardOrDisjoint _ _ hd, cardOrDisjoint _ _ he]

theorem graph_cut_guard_eq (G : Graph n) (active color : VertexSet n)
    (u : Fin n) (hu : active u = true) :
    cardinal (G.cutGuard active color u) =
      cardinal (G.cutCross active color u) + cardinal (G.cutNeutral active u) := by
  have hc : G.cutGuard active color u =
      (fun v => G.cutCross active color u v || G.cutNeutral active u v) := by
    funext v
    unfold Graph.cutCross Graph.cutNeutral Graph.activePair Graph.cutGuard colorClass
    rw [hu]
    cases G.adj u v <;> cases active v <;> cases color u <;> cases color v <;> rfl
  rw [hc]
  apply cardOrDisjoint
  intro v
  unfold Graph.cutCross Graph.cutNeutral Graph.activePair
  rw [hu]
  cases G.adj u v <;> cases active v <;> cases color u <;> cases color v <;> rfl

/-- Convert two counted vertices into two distinct actual witnesses. -/
theorem two_vertices_of_cardinal {n : Nat} (S : VertexSet n)
    (h : 2 ≤ cardinal S) : ∃ v w, v ≠ w ∧ S v = true ∧ S w = true := by
  let t := (List.finRange n).filter S
  have hl : 2 ≤ t.length := h
  have hN : t.Nodup := List.Pairwise.sublist List.filter_sublist (listFinNodup n)
  cases ht : t with
  | nil => simp [ht] at hl
  | cons v l =>
      cases l with
      | nil => simp [ht] at hl
      | cons w r =>
          have hn : (v :: w :: r).Nodup := by simpa only [ht] using hN
          have hv : v ∈ t := by simp [ht]
          have hw : w ∈ t := by simp [ht]
          exact ⟨v, w, fun e => (List.nodup_cons.mp hn).1
            (by simp [e]), (List.mem_filter.mp hv).2, (List.mem_filter.mp hw).2⟩

private theorem guard_effective_of_pins (G : Graph n) (active color : VertexSet n)
    (pins : Fin n → Option Bool) (hcolor : RespectsPins pins color)
    (u v : Fin n) (b : Bool) (hpin : pins u = some b) (edge : G.adj u v = true)
    (hguard : active v = false ∨ pins v = some (!b)) :
    G.cutGuard active color u v = true := by
  unfold Graph.cutGuard colorClass
  rw [edge, hcolor u b hpin]
  rcases hguard with hguard | hguard
  · simp [hguard]
  · have hv := hcolor v (!b) hguard
    cases b <;> simp [hv]

/-- A checked partial coloring extends by a maximum cut on active vertices.
Pinned vertices already have two pinned opposite or inactive neighbors;
unpinned active vertices need degree at least three. -/
theorem pinned_maxcut_completion (G : Graph n) (active : VertexSet n)
    (pins : Fin n → Option Bool)
    (free_high : ∀ u, active u = true → pins u = none → 3 ≤ G.degree u)
    (pinned_guard : ∀ u b, active u = true → pins u = some b →
      ∃ v w, v ≠ w ∧ G.adj u v = true ∧ G.adj u w = true ∧
        (active v = false ∨ pins v = some (!b)) ∧
        (active w = false ∨ pins w = some (!b))) :
    ∃ color, RespectsPins pins color ∧
      ∀ u, active u = true →
        ∃ v w, v ≠ w ∧ G.cutGuard active color u v = true ∧
          G.cutGuard active color u w = true := by
  let seed := fun u => (pins u).getD false
  have hseed : RespectsPins pins seed := by
    intro u b hp
    simp [seed, hp]
  obtain ⟨color, hcolor, hmax⟩ :=
    exists_max_two_colors (RespectsPins pins) (G.cutScore active) seed hseed
  refine ⟨color, hcolor, ?_⟩
  intro u hu
  cases hp : pins u with
  | none =>
      apply two_vertices_of_cardinal
      rw [graph_cut_guard_eq G active color u hu]
      apply two_guards_of_nonimproving_flip
      · exact graph_cut_balance_at_free G active color pins hcolor hmax u hp
      · rw [← graph_cut_degree_eq G active color u hu]
        exact free_high u hu hp
  | some b =>
      obtain ⟨v, w, hvw, hv, hw, hvg, hwg⟩ := pinned_guard u b hu hp
      exact ⟨v, w, hvw,
        guard_effective_of_pins G active color pins hcolor u v b hp hv hvg,
        guard_effective_of_pins G active color pins hcolor u w b hp hw hwg⟩

theorem cardinal_split_colorClasses {n : Nat} (act col : VertexSet n) :
    cardinal (colorClass act col false) + cardinal (colorClass act col true) =
      cardinal act := by
  have hd : ∀ v, (colorClass act col false v && colorClass act col true v) = false := by
    intro v
    unfold colorClass
    cases act v <;> cases col v <;> rfl
  rw [← cardOrDisjoint _ _ hd]
  congr 1
  funext v
  unfold colorClass
  cases act v <;> cases col v <;> rfl

theorem omittable_colorClass_of_guards (G : Graph n) (active color : VertexSet n)
    (all_guards : ∀ u, active u = true →
      ∃ v w, v ≠ w ∧ G.cutGuard active color u v = true ∧
        G.cutGuard active color u w = true) (b : Bool) :
    Omittable G (colorClass active color b) := by
  intro u hu
  have hu' : active u = true ∧ color u = b := by
    simpa [colorClass] using hu
  obtain ⟨v, w, hvw, hv, hw⟩ := all_guards u hu'.1
  have hv' : G.adj u v = true ∧ colorClass active color b v = false := by
    simpa [Graph.cutGuard, hu'.2] using hv
  have hw' : G.adj u w = true ∧ colorClass active color b w = false := by
    simpa [Graph.cutGuard, hu'.2] using hw
  exact ⟨v, w, hvw, hv'.1, hw'.1, hv'.2, hw'.2⟩

/-- Without pins, any subset of vertices of ambient degree at least
three has a partition into two separately omittable classes. -/
theorem maxcut_degree_three_partition (G : Graph n) (active : VertexSet n)
    (high : ∀ u, active u = true → 3 ≤ G.degree u) :
    ∃ A B : VertexSet n, Omittable G A ∧ Omittable G B ∧
      cardinal A + cardinal B = cardinal active := by
  obtain ⟨color, _, guards⟩ := pinned_maxcut_completion G active (fun _ => none)
    (fun u hu _ => high u hu) (by intro u b hu hp; contradiction)
  exact ⟨colorClass active color false, colorClass active color true,
    omittable_colorClass_of_guards G active color guards false,
    omittable_colorClass_of_guards G active color guards true,
    cardinal_split_colorClasses active color⟩

end Formal384b

