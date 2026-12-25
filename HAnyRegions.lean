module

public import HAnyMeet
public import HAnySingle

@[expose] public section

namespace Formal384b.HubFork.Layout
open H12One (Trail)
open H12Two (neigh)
variable {n : Nat} {G : Graph n} {U V S : Finset (Fin n)} {a b : Fin n} (L : Layout G)

def outside := L.W \ L.band

theorem privateZone (h : (a = L.p ∧ b = L.q) ∨ (a = L.q ∧ b = L.p))
    (first : 2 ≤ ((neigh G a L.W).erase b).card)
    (cover : ∀ i ∈ L.band, i ∈ U ∨ i ∈ V) (ub : U ⊆ L.band)
    (apart : ∀ i ∈ U, i ∉ V) (root : a ∈ U) (other : b ∈ V)
    (sep : ∀ i ∈ U, ∀ j ∈ V, G.adj i j ≠ true) :
    Zone G L.s (L.W \ V) U a b := by
  have same (i) (iu : i ∈ U) : neigh G i (L.W \ V) = neigh G i L.W := by
    ext j
    constructor
    · intro h
      obtain ⟨jv,ij⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp jv).1,ij⟩
    intro h
    obtain ⟨jw,ij⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨jw,fun jv => sep i iu j jv ij⟩,ij⟩
  refine ⟨fun i hi => Finset.mem_sdiff.mpr ⟨L.bandSub (ub hi),apart i hi⟩,
    root,fun h => apart _ h other,by rw [same _ root]; exact first,?_,?_⟩
  · intro i iu ia
    have ib : i ≠ b := fun eq => apart _ iu (eq.symm ▸ other)
    have ip : i ≠ L.p := by rcases h with h|h; exact h.1 ▸ ia; exact h.2 ▸ ib
    have iq : i ≠ L.q := by rcases h with h|h; exact h.2 ▸ ib; exact h.1 ▸ ia
    have dark' : i ∈ L.dark :=
      (Finset.mem_insert.mp ((Finset.mem_insert.mp (ub iu)).resolve_left ip)).resolve_left iq
    change 4 ≤ (neigh G i (L.W \ V)).card
    rw [same _ iu]
    exact L.high _ (L.bandSub (ub iu)) iq (Finset.mem_filter.mp dark').2
  intro _ _ j h _ dark'
  obtain ⟨jw,jv⟩ := Finset.mem_sdiff.mp h
  have jb : j ∈ L.band := Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨jw,dark'⟩))
  exact (cover j jb).resolve_right jv

theorem regions (diff : L.p ≠ L.r) (mark : G.adj L.s L.q = true)
    (no : ¬ L.Joined) :
    ∃ U V, U ⊆ L.band ∧ V ⊆ L.band ∧ (∀ i ∈ U, i ∉ V) ∧
      Offers G L.s L.outside U L.p L.q true ∧ Offers G L.s L.outside V L.q L.p false := by
  classical
  let U := L.band.filter (fun i => ∃ S ⊆ L.band, Trail G L.p S i)
  let V := L.band \ U
  have ub : U ⊆ L.band := Finset.filter_subset _ _
  have vb : V ⊆ L.band := Finset.sdiff_subset
  have apart (i) (iu : i ∈ U) (iv : i ∈ V) : False := (Finset.mem_sdiff.mp iv).2 iu
  have cover (i) (ib : i ∈ L.band) : i ∈ U ∨ i ∈ V := by
    by_cases iu : i ∈ U
    · exact Or.inl iu
    exact Or.inr (Finset.mem_sdiff.mpr ⟨ib,iu⟩)
  have pb : L.p ∈ L.band := Finset.mem_insert_self _ _
  have qb : L.q ∈ L.band := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have pu : L.p ∈ U := Finset.mem_filter.mpr ⟨pb,{L.p},Finset.singleton_subset_iff.mpr pb,
    Trail.root _ _⟩
  have qv : L.q ∈ V := Finset.mem_sdiff.mpr ⟨qb,fun m => no (Finset.mem_filter.mp m).2⟩
  have sep (i) (iu : i ∈ U) (j) (jv : j ∈ V) (ij : G.adj i j = true) : False := by
    obtain ⟨_,T,tb,path⟩ := Finset.mem_filter.mp iu
    obtain ⟨D,dt,ext⟩ := path.more ij
    exact apart j (Finset.mem_filter.mpr ⟨vb jv,D,
      dt.trans (Finset.insert_subset (vb jv) tb),ext⟩) jv
  have left := L.privateZone (Or.inl ⟨rfl,rfl⟩) (L.firstP diff mark)
    cover ub apart pu qv sep
  have right := L.privateZone (Or.inr ⟨rfl,rfl⟩) L.firstQ
    (fun i h => (cover i h).symm) vb (fun i v u => apart i u v) qv pu
    (fun i iv j ju ij => sep j ju i iv ((G.symm _ _).trans ij))
  have rb : L.r ∈ L.outside := Finset.mem_sdiff.mpr ⟨L.rw,L.rOff diff⟩
  have tb : L.t ∈ L.outside := Finset.mem_sdiff.mpr ⟨L.tw,L.tOff⟩
  have out (i) (ii : i ∈ L.outside) : i ∉ L.band := (Finset.mem_sdiff.mp ii).2
  refine ⟨U,V,ub,vb,apart,(left.options true).offers ?_
    (fun i h hu => out _ h (ub hu)) rb tb L.rt,(right.options false).offers ?_
    (fun i h hv => out _ h (vb hv)) rb tb L.rt⟩
  · intro i hi
    obtain ⟨h,iu⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨iw,iv⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨iw,fun ib => iv ((cover _ ib).resolve_left iu)⟩
  intro i hi
  obtain ⟨h,iv⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨iw,iu⟩ := Finset.mem_sdiff.mp h
  exact Finset.mem_sdiff.mpr ⟨iw,fun ib => iv ((cover _ ib).resolve_left iu)⟩

#print axioms Formal384b.HubFork.Layout.regions
end Formal384b.HubFork.Layout
