module

public import HAnchorReverseDec12
public import HAnchorBlueDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q f g : Fin n}
variable {S : Solo m G t p q A B}

/-- One selected B fragile site; other B fragiles are allowed. -/
structure BFrame (S : Solo m G t p q A B) (f g : Fin n) : Prop where
  zero : (flimsy G A B {p,q}).card = 0
  ff : f ∈ flimsy G B A (anchors G {p,q} B)
  mate : nbr G B f = {g}

theorem Blue.frame (F : Blue S f g) : BFrame S f g := ⟨F.zero,F.ff,F.mate⟩

namespace BFrame
variable (F : BFrame S f g)

def R (_ : BFrame S f g) : Nodes n := nbr G A f
noncomputable def V (_ : BFrame S f g) : Nodes n := (B \ S.X).erase g

include F
theorem fb : f ∈ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp F.ff).1).1
theorem fx : f ∉ S.X := (Finset.mem_sdiff.mp (Finset.mem_filter.mp F.ff).1).2
theorem fLow : G.trianglesAt f ≤ 3 := (S.rankB f F.ff).2.2.2
theorem fA : degreeOn G A f = 2 := (S.rankB f F.ff).2.1
theorem fB : degreeOn G B f = 1 := (S.rankB f F.ff).1
theorem ft : f ∈ S.T := Finset.mem_filter.mpr ⟨F.fb,F.fA⟩
theorem gHit : g ∈ nbr G B f := by rw [F.mate]; simp
theorem gb : g ∈ B := (Finset.mem_filter.mp F.gHit).1
theorem fg : G.adj f g = true := (Finset.mem_filter.mp F.gHit).2
theorem ne : f ≠ g := edgeNe G F.fg
theorem fv : f ∈ F.V := Finset.mem_erase.mpr ⟨F.ne,Finset.mem_sdiff.mpr ⟨F.fb,F.fx⟩⟩
theorem vb : F.V ⊆ B := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).1
theorem vx {z} (zv : z ∈ F.V) : z ∉ S.X :=
  (Finset.mem_sdiff.mp (Finset.mem_erase.mp zv).2).2
theorem vg {z} (zv : z ∈ F.V) : z ≠ g := (Finset.mem_erase.mp zv).1
theorem vf {z} (zv : z ∈ F.V) : G.adj f z ≠ true := by
  intro e
  have h : z ∈ nbr G B f := Finset.mem_filter.mpr ⟨F.vb zv,e⟩
  rw [F.mate,Finset.mem_singleton] at h
  exact F.vg zv h

theorem rSize : F.R.card = 2 := F.fA
theorem ra : F.R ⊆ A := Finset.filter_subset _ _
theorem seen {a} (ar : a ∈ F.R) : G.adj a f = true :=
  (G.symm _ _).trans (Finset.mem_filter.mp ar).2

def Intruder (v : Fin n) : Prop :=
  v ∈ F.V ∧ v ≠ f ∧ 1 ≤ degreeOn G B v ∧ ∃ a ∈ F.R, G.adj a v = true

theorem other (a : Fin n) (ar : a ∈ F.R) : ∃ c ∈ F.R, c ≠ a := by
  have le := Finset.card_erase_of_mem ar
  have size := F.rSize
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (F.R.erase a).card by omega)
  exact ⟨c,(Finset.mem_erase.mp hc).2,(Finset.mem_erase.mp hc).1⟩

theorem peer {a c : Fin n} (ar : a ∈ F.R) (cr : c ∈ F.R) (ne : c ≠ a)
    {w : Fin n} (wr : w ∈ F.R) (wa : w ≠ a) : w = c := by
  have le := Finset.card_erase_of_mem ar
  rw [F.rSize] at le
  exact Finset.card_le_one.mp le.le w (Finset.mem_erase.mpr ⟨wa,wr⟩)
    c (Finset.mem_erase.mpr ⟨ne,cr⟩)

theorem trade {v : Fin n} (hit : F.Intruder v) {a c : Fin n}
    (ar : a ∈ F.R) (cr : c ∈ F.R) (ne : c ≠ a) (av : G.adj a v = true) :
    off G A c = 3 ∧ G.adj c v = true ∧ G.adj c a ≠ true := by
  obtain ⟨z,za,ne',h⟩ := S.reverseExchange f v a F.fb (F.vb hit.1) (F.ra ar)
    F.fx (F.vx hit.1) hit.2.1.symm (F.vf hit.1) F.fB.ge hit.2.2.1 (F.seen ar) av
  rcases h with ⟨fl,_,_⟩ | ⟨d,zf,zv,miss⟩
  · rw [Finset.card_eq_zero.mp F.zero] at fl
    exact False.elim (Finset.notMem_empty _ fl)
  have zr : z ∈ F.R := Finset.mem_filter.mpr ⟨za,(G.symm _ _).trans zf⟩
  have eq := F.peer ar cr ne zr ne'
  subst z
  exact ⟨d,zv,miss⟩

theorem together {v : Fin n} (hit : F.Intruder v) (a : Fin n) (ar : a ∈ F.R) :
    G.adj a v = true := by
  obtain ⟨x,xr,xv⟩ := hit.2.2.2
  by_cases ne : a = x
  · subst a; exact xv
  · exact (F.trade hit xr ar ne xv).2.1

theorem exposed {v : Fin n} (hit : F.Intruder v) (a : Fin n) (ar : a ∈ F.R) :
    off G A a = 3 ∧ (∀ c ∈ F.R, G.adj a c ≠ true) ∧ G.adj a g = true := by
  obtain ⟨c,cr,ca⟩ := F.other a ar
  have loss := F.trade hit cr ar ca.symm (F.together hit c cr)
  have miss (w : Fin n) (wr : w ∈ F.R) : G.adj a w ≠ true := by
    by_cases e : w = a
    · subst w; simp [G.loopless]
    · rw [F.peer ar cr ca wr e]; exact loss.2.2
  refine ⟨loss.1,miss,?_⟩
  obtain ⟨u,au,fu⟩ := S.C.paid a f (F.seen ar)
  have hi := S.highOnly (S.bHigh F.fb) (S.bOff F.fb) u fu
  rw [← S.cut.cover] at hi
  rcases Finset.mem_union.mp hi with ua | ub
  · exact False.elim (miss u (Finset.mem_filter.mpr ⟨ua,fu⟩) au)
  · have h : u ∈ nbr G B f := Finset.mem_filter.mpr ⟨ub,fu⟩
    rw [F.mate,Finset.mem_singleton] at h
    subst u; exact au

theorem triple {v : Fin n} (hit : F.Intruder v) (a : Fin n) (ar : a ∈ F.R) :
    a ∉ ({p,q} : Nodes n) ∧ nbr G B a = {f,g,v} ∧ degreeOn G A a ≤ 2 := by
  obtain ⟨d,_,ag⟩ := F.exposed hit a ar
  have sub : ({f,g,v} : Nodes n) ⊆ nbr G B a :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨F.fb,F.seen ar⟩)
      (Finset.insert_subset (Finset.mem_filter.mpr ⟨F.gb,ag⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨F.vb hit.1,F.together hit a ar⟩)))
  have three : ({f,g,v} : Nodes n).card = 3 := by
    simp [F.ne,hit.2.1.symm,(F.vg hit.1).symm]
  have le : 3 ≤ degreeOn G B a := three ▸ Finset.card_le_card sub
  have ap : a ∉ ({p,q} : Nodes n) := by
    intro pin
    have off := S.rootOff a pin
    omega
  rw [S.offA (F.ra ar) ap] at d
  have strict := S.strictA a (F.ra ar) ap
  have bound : (nbr G B a).card ≤ ({f,g,v} : Nodes n).card := d.le.trans three.ge
  exact ⟨ap,(Finset.eq_of_subset_of_card_le sub bound).symm,by omega⟩

theorem only {v : Fin n} (hit : F.Intruder v) {w : Fin n} (wv : w ∈ F.V)
    (wf : w ≠ f) (a : Fin n) (ar : a ∈ F.R) (aw : G.adj a w = true) : w = v := by
  have h : w ∈ nbr G B a := Finset.mem_filter.mpr ⟨F.vb wv,aw⟩
  rw [(F.triple hit a ar).2.1] at h
  simpa [wf,F.vg wv] using h

end BFrame
#print axioms BFrame.trade
#print axioms BFrame.exposed
#print axioms BFrame.triple
#print axioms BFrame.only
end Formal384b.Anchored
