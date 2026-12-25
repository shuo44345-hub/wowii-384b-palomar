module

public import HAnchorTwinRichDec12

@[expose] public section

namespace Formal384b.Anchored
open EarMatching H11Rank H11SinglePendant H11SinglePendant.Cycle H11Strict H11Reserve
variable {n m : Nat} {G : Graph n} {A B : Nodes n} {t p q a c u v w : Fin n}
variable {S : Solo m G t p q A B}
namespace BlueDuo
variable (F : BlueDuo S a c u v)
include F

variable {b k y : Fin n}

theorem unanchoredThin (empty : S.X.card = 0) {r : Fin n} (rb : r ∈ B) : Thin G A r :=
  S.quiet F.left.zero r rb (by rw [Finset.card_eq_zero.mp empty]; simp)

theorem quietTriple (empty : S.X.card = 0) (Z : BFrame S b k)
    (ww : w ∈ F.W) (iso : degreeOn G B w = 0) (wk : w ≠ k)
    (ya : y ∈ A) (yp : y ∉ ({p,q} : Nodes n)) (out : y ∉ F.left.R ∪ F.right.R)
    (miss : G.adj y b ≠ true)
    (yk : G.adj y k = true) (yw : G.adj y w = true) (d : off G A y = 3) : False := by
  let N := nbr G B y
  have sub : N ⊆ B := Finset.filter_subset _ _
  have kn : k ∈ N := Finset.mem_filter.mpr ⟨Z.gb,yk⟩
  have wn : w ∈ N.erase k := Finset.mem_erase.mpr ⟨wk,Finset.mem_filter.mpr ⟨F.wB ww,yw⟩⟩
  have size : N.card = 3 := by rw [S.offA ya yp] at d; exact d
  have ek : degreeOn G N k = 0 := by
    apply FreeEar.isolated
    intro r rn kr
    have e := F.unanchoredThin empty Z.gb r b kr ((G.symm _ _).trans Z.fg)
      (S.cut.toRule.swap.out (sub rn)) (S.cut.toRule.swap.out Z.fb)
    subst r
    exact miss (Finset.mem_filter.mp rn).2
  have ew : degreeOn G (N.erase k) w = 0 := by
    apply FreeEar.isolated
    intro r rn wr
    have pos : 0 < degreeOn G B w :=
      Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨sub (Finset.mem_erase.mp rn).2,wr⟩⟩
    omega
  have cap := edgeBound G ((N.erase k).erase w)
  rw [Finset.card_erase_of_mem wn,Finset.card_erase_of_mem kn,size] at cap
  have low := ((F.thinOutside empty ya yp out).restrict
    (S := N) (fun _ rb yr => Finset.mem_filter.mpr ⟨rb,yr⟩)).bound
  rw [H11Strict.edgeErase G kn,H11Strict.edgeErase G wn,ek,ew,size] at low
  have no := S.cut.toRule.out ya
  have high := F.otherLow (S.aHigh ya) (fun e => no (e.symm ▸ F.left.fb))
    (fun e => no (e.symm ▸ F.right.fb))
  omega

open H11Strict.Even (degreeTriple)

theorem keepRest (empty : S.X.card = 0) (Z : BFrame S b k)
    (ww : w ∈ F.W) (iso : degreeOn G B w = 0) (wb : w ≠ b) (wk : w ≠ k)
    (O : Nodes n) (side : Z.R ∪ O = F.left.R ∪ F.right.R)
    (miss : ∀ x ∈ O, G.adj x w ≠ true)
    (rich : RichPair G {p,q} Z.R (nbr G A w)) (ya : y ∈ A) (yo : y ∉ Z.R) :
    2 + degreeOn G {b,k,w} y ≤ off G A y + degreeOn G Z.R y := by
  have yb : G.adj y b ≠ true := fun e => yo (Finset.mem_filter.mpr ⟨ya,(G.symm _ _).trans e⟩)
  rw [degreeTriple G _ Z.ne wb.symm wk.symm,bitOff G y b yb]
  have high := F.thirdOff ya (by rw [Finset.card_eq_zero.mp (F.noLight empty)]; simp)
  have lk := bitLe G y k
  have lw := bitLe G y w
  by_contra bad
  have yk := edgeOfBit G y k (by omega)
  have yw := edgeOfBit G y w (by omega)
  by_cases pin : y ∈ ({p,q} : Nodes n)
  · obtain ⟨r,hr,yr⟩ := rich.reach (by simp [S.ne]) Z.rSize pin
    have pos : 0 < degreeOn G Z.R y :=
      Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,yr⟩⟩
    omega
  have out : y ∉ F.left.R ∪ F.right.R := by
    rw [← side]
    exact fun h => (Finset.mem_union.mp h).elim yo (fun h' => miss y h' yw)
  exact F.quietTriple empty Z ww iso wk ya pin out yb yk yw (by omega)

end BlueDuo
#print axioms BlueDuo.quietTriple
#print axioms BlueDuo.keepRest
end Formal384b.Anchored
