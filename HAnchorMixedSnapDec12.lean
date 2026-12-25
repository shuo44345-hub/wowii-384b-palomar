module

public import HAnchorMixedFrameDec12
public import HAnchorMixedFanDec12

@[expose] public section

namespace Formal384b.Anchored.Mixed
open H11Strict H11Rank H11SinglePendant H11SinglePendant.Cycle
variable {n m : Nat} {G : Graph n} {A B C : Nodes n} {t p q x u y z : Fin n}

namespace Frame
variable (D : Frame m G t p q x u y z A B)
include D

theorem fanA : Fan G A B D.K x u where
  inside := D.xA
  mate := D.ax
  cross := rfl
  size := D.kSize
  total w xw := by
    rw [D.cut.cover]
    exact D.toSolo.highOnly (D.toSolo.aHigh D.xA) D.xOut w xw
  paid r cr := D.C.paid x r (Finset.mem_filter.mp cr).2

theorem fanB : Fan G B A D.R y z where
  inside := D.yB
  mate := D.by'
  cross := rfl
  size := D.rSize
  total w yw := by
    rw [Finset.union_comm,D.cut.cover]
    exact D.toSolo.highOnly (D.toSolo.bHigh D.yB) (D.toSolo.bOff D.yB) w yw
  paid r cr := D.C.paid y r (Finset.mem_filter.mp cr).2

theorem snapAnchor {r s} (rk : r ∈ D.K) (sk : s ∈ D.K) (ne : s ≠ r)
    (no : G.adj s r ≠ true) (lo : degreeOn G A s = 2) : False := by
  have hit := D.fanA.both rk sk ne no
  have su := D.fanA.shared sk (hit s sk)
  have ru := D.fanA.shared rk (hit r rk)
  have rows : nbr G A s = {x,u} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset
        (Finset.mem_filter.mpr ⟨D.xA,(G.symm _ _).trans (Finset.mem_filter.mp sk).2⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨D.uA,su⟩))
    change degreeOn G A s ≤ _
    rw [lo]; simp [edgeNe G D.xu]
  have sc := D.tCase (Finset.mem_filter.mpr ⟨D.kB sk,lo⟩)
  have sx : s ∈ D.toSolo.X := sc.resolve_left (fun h => D.miss (h ▸ (Finset.mem_filter.mp sk).2))
  obtain ⟨i,il,eq⟩ := D.toSolo.witness sx
  have is' := (Finset.mem_filter.mp (show s ∈ nbr G B i by rw [eq]; simp)).2
  have mem : i ∈ nbr G A s := Finset.mem_filter.mpr ⟨D.toSolo.la il,(G.symm _ _).trans is'⟩
  rw [rows,Finset.mem_insert,Finset.mem_singleton] at mem
  have iu := mem.resolve_left (fun e => D.xOut (e ▸ (Finset.mem_filter.mp il).1))
  subst i
  have seen : r ∈ nbr G B u := Finset.mem_filter.mpr ⟨D.kB rk,(G.symm _ _).trans ru⟩
  rw [eq,Finset.mem_singleton] at seen
  exact ne seen.symm

theorem iaProfile {a} (ha : a ∈ D.IA) : Profile G A D.K x u a := by
  obtain ⟨au,ax,au',act,hit⟩ := Finset.mem_filter.mp ha
  have ap := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp au).1).2
  have miss : G.adj x a ≠ true := by
    intro edge
    have mem : a ∈ nbr G A x := Finset.mem_filter.mpr ⟨D.Usub au,edge⟩
    rw [D.ax,Finset.mem_singleton] at mem
    exact au' mem
  apply D.fanA.lock (D.Usub au) ax au' hit
  intro r rk ra
  obtain ⟨s,sb,sr,block⟩ := D.toSolo.exchangeRaw x a r D.xA (D.Usub au) (D.kB rk) D.xOut ap
    ax.symm miss D.xOne.ge act ((G.symm _ _).trans (Finset.mem_filter.mp rk).2) ra
  rcases block with ⟨lo,e,h⟩|⟨eq,sx,sa,no⟩
  · have clear := D.unexposed au (show s ∈ D.toSolo.T from Finset.mem_filter.mpr ⟨sb,lo⟩)
    have sk : s ∈ D.K := Finset.mem_filter.mpr ⟨sb,(G.symm _ _).trans (e.resolve_right clear)⟩
    exact False.elim (D.snapAnchor rk sk sr (fun e => clear (h e).2) lo)
  exact ⟨s,Finset.mem_filter.mpr ⟨sb,(G.symm _ _).trans sx⟩,sr,no,eq.le,sa⟩

theorem ibProfile {b} (hb : b ∈ D.IB) : Profile G B D.R y z b := by
  obtain ⟨bv,by',bz,act,hit⟩ := Finset.mem_filter.mp hb
  have bx := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp bv).1).2
  have miss : G.adj y b ≠ true := by
    intro edge
    have mem : b ∈ nbr G B y := Finset.mem_filter.mpr ⟨D.Vsub bv,edge⟩
    rw [D.by',Finset.mem_singleton] at mem
    exact bz mem
  apply D.fanB.lock (D.Vsub bv) by' bz hit
  intro r rr rb
  obtain ⟨s,sa,sr,block⟩ := D.toSolo.reverseExchange y b r D.yB (D.Vsub bv) (D.rA rr)
    D.yOut bx by'.symm miss D.yOne.ge act ((G.symm _ _).trans (Finset.mem_filter.mp rr).2) rb
  rcases block with ⟨frag,e,_⟩|⟨eq,sy,sb,no⟩
  · rw [D.fa,Finset.mem_singleton] at frag
    subst s
    exact False.elim ((Finset.mem_sdiff.mp bv).2
      (Finset.mem_filter.mpr ⟨D.Vsub bv,e.resolve_left D.miss⟩))
  have bound : degreeOn G B s ≤ 3 := by
    by_cases pin : s ∈ ({p,q} : Nodes n)
    · rw [D.toSolo.rootOff s pin] at eq; omega
    rw [D.toSolo.offA sa pin] at eq; omega
  exact ⟨s,Finset.mem_filter.mpr ⟨sa,(G.symm _ _).trans sy⟩,sr,no,bound,sb⟩

#print axioms snapAnchor
#print axioms iaProfile
#print axioms ibProfile

end Frame
end Formal384b.Anchored.Mixed
