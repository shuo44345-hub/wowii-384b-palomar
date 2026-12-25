module

public import H12OneCorridor
public import H12OneOdd

@[expose] public section

namespace Formal384b.H12One.Frame
open EdgeSplit H12Two H11Rank
variable {n : Nat} {G : Graph n} {x y z : Fin n} (F : Frame G)

def Branch (x : Fin n) : Prop :=
  ∃ y ∈ F.J, y ∉ F.R ∧ G.adj x y = true

def Only : Prop :=
  ∀ x ∈ F.R, F.Branch x → ∀ y ∈ F.R, F.Branch y → x = y

def Free (x : Fin n) : Prop :=
  x ∈ F.R ∧ x ≠ F.a ∧ x ≠ F.b ∧ ¬ F.Branch x

theorem twoJ (hx : x ∈ F.J) : 2 ≤ degreeOn G F.J x := by
  have hi := F.floor x hx
  have eq := degInsert G x F.e F.J (Finset.notMem_erase _ _)
  have back : insert F.e F.J = F.K := Finset.insert_erase F.mem
  rw [back] at eq
  cases e : G.adj x F.e <;> rw [e] at eq <;> simp only [Bool.toNat_false,Bool.toNat_true] at eq <;> omega

theorem rightOff (hx : x ∈ F.J) (y : Fin n) :
    ∃ z ∈ F.J, z ≠ y ∧ G.adj x z = true := by
  have size : 1 < (neigh G x F.J).card := F.twoJ hx
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp size
  obtain ⟨uj,xu⟩ := Finset.mem_filter.mp hu
  obtain ⟨vj,xv⟩ := Finset.mem_filter.mp hv
  by_cases uy : u = y
  · subst u; exact ⟨v,vj,ne.symm,xv⟩
  exact ⟨u,uj,uy,xu⟩

theorem stay (nb : ¬ F.Branch x) (yj : y ∈ F.J) (xy : G.adj x y = true) : y ∈ F.R := by
  by_contra off
  exact nb ⟨y,yj,off,xy⟩

theorem someFree (no : ¬ Even G F.J F.a F.b) (one : F.Only) : ∃ x, F.Free x := by
  by_contra none
  have must (i : Fin n) (ir : i ∈ F.R) (ia : i ≠ F.a) (ib : i ≠ F.b) : F.Branch i := by
    by_contra nb
    exact none ⟨i,ir,ia,ib,nb⟩
  have offA : ¬ F.Branch F.a := by
    intro ba
    have nb : ¬ F.Branch F.b := fun bb => F.ne (one _ F.inA ba _ F.inB bb)
    obtain ⟨v,vj,va,bv⟩ := F.rightOff F.right F.a
    have vr := F.stay nb vj bv
    exact va (one _ vr (must _ vr va (distinct bv).symm) _ F.inA ba)
  obtain ⟨u,uj,ub,au⟩ := F.rightOff F.left F.b
  have ur := F.stay offA uj au
  have bu := must _ ur (distinct au).symm ub
  have offB : ¬ F.Branch F.b := fun bb => ub (one _ ur bu _ F.inB bb)
  obtain ⟨v,vj,va,bv⟩ := F.rightOff F.right F.a
  have vr := F.stay offB vj bv
  have eq := one _ vr (must _ vr va (distinct bv).symm) _ ur bu
  exact noCommon no F.left F.right F.ne uj au (eq ▸ bv)

theorem freeRank (no : ¬ Even G F.J F.a F.b) (hx : F.Free x) :
    G.trianglesAt x = degreeOn G F.J x ∧ 3 ≤ G.trianglesAt x := by
  obtain ⟨xr,xa,xb,nb⟩ := hx
  have rank := F.count x (F.rj xr) xa xb (by
    intro y yj xy z zj xz yz
    have yr := F.stay nb yj xy
    exact (F.link xr yr (distinct xy)).noTriangle F.rj no xy zj xz yz)
  exact ⟨rank,by rw [rank]; exact F.off x (F.rj xr) xa xb⟩

/-- A highest-rank unbranched interior vertex of rank d has d
    neighbors. At most one is a terminal and at most one branches.
    The remaining d-2 would need distinct ranks in [3,d), impossible. -/
theorem many (no : ¬ Even G F.J F.a F.b) :
    ∃ x ∈ F.R, F.Branch x ∧ ∃ y ∈ F.R, F.Branch y ∧ x ≠ y := by
  classical
  by_contra bad
  have one : F.Only := by
    intro x xr bx y yr by'
    by_contra ne
    exact bad ⟨x,xr,bx,y,yr,by',ne⟩
  obtain ⟨w,fw⟩ := F.someFree no one
  let U := F.J.filter F.Free
  have uw : w ∈ U := Finset.mem_filter.mpr ⟨F.rj fw.1,fw⟩
  obtain ⟨x,xu,best⟩ := Finset.exists_max_image U G.trianglesAt ⟨w,uw⟩
  obtain ⟨xj,fx⟩ := Finset.mem_filter.mp xu
  obtain ⟨count,lo⟩ := F.freeRank no fx
  let N := neigh G x F.J
  let port := fun i => i = F.a ∨ i = F.b
  let M := N.filter (fun i => ¬ port i)
  let B := M.filter (fun i => ¬ F.Branch i)
  have nsize : N.card = G.trianglesAt x := count.symm
  have allR (i) (iN : i ∈ N) : i ∈ F.R := by
    obtain ⟨h,e⟩ := Finset.mem_filter.mp iN
    exact F.stay fx.2.2.2 h e
  have aOnly : (N.filter port).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨un,up⟩ := Finset.mem_filter.mp hu
    obtain ⟨vn,vp⟩ := Finset.mem_filter.mp hv
    have ux := (G.symm u x).trans (Finset.mem_filter.mp un).2
    have vx := (G.symm v x).trans (Finset.mem_filter.mp vn).2
    rcases up with rfl|rfl <;> rcases vp with rfl|rfl
    · rfl
    · exact False.elim (noCommon no F.left F.right F.ne xj ux vx)
    · exact False.elim (noCommon no F.left F.right F.ne xj vx ux)
    · rfl
  have bOnly : (M.filter F.Branch).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    obtain ⟨um,bu⟩ := Finset.mem_filter.mp hu
    obtain ⟨vm,bv⟩ := Finset.mem_filter.mp hv
    exact one _ (allR _ (Finset.mem_filter.mp um).1) bu _
      (allR _ (Finset.mem_filter.mp vm).1) bv
  have small (i) (hi : i ∈ B) :
      i ∈ F.J ∧ 3 ≤ G.trianglesAt i ∧ G.trianglesAt i < G.trianglesAt x := by
    obtain ⟨im,nb⟩ := Finset.mem_filter.mp hi
    obtain ⟨in',np⟩ := Finset.mem_filter.mp im
    obtain ⟨ij,xi⟩ := Finset.mem_filter.mp in'
    have fi : F.Free i := ⟨allR _ in',fun e => np (Or.inl e),fun e => np (Or.inr e),nb⟩
    have top := best i (Finset.mem_filter.mpr ⟨ij,fi⟩)
    have ne : G.trianglesAt i ≠ G.trianglesAt x :=
      fun eq => distinct xi (F.inj xj ij eq.symm)
    exact ⟨ij,(F.freeRank no fi).2,lt_of_le_of_ne top ne⟩
  let code := fun i => G.trianglesAt i - 3
  have mono : Set.InjOn code (↑B : Set (Fin n)) := by
    intro i hi j hj eq
    obtain ⟨ij,fi,_⟩ := small i hi
    obtain ⟨jj,fj,_⟩ := small j hj
    unfold code at eq
    exact F.inj ij jj (by omega)
  have range : B.image code ⊆ Finset.range (G.trianglesAt x - 3) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨_,low,high⟩ := small i hi
    exact Finset.mem_range.mpr (by unfold code; omega)
  have cap := Finset.card_le_card range
  rw [Finset.card_image_of_injOn mono,Finset.card_range] at cap
  have c1 : (N.filter port).card + M.card = N.card :=
    Finset.card_filter_add_card_filter_not (s := N) port
  have c2 : (M.filter F.Branch).card + B.card = M.card :=
    Finset.card_filter_add_card_filter_not (s := M) F.Branch
  omega

#print axioms Formal384b.H12One.Frame.many
end Formal384b.H12One.Frame
