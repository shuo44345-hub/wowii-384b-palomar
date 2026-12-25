module

public import HAnyEarReduceDec12
public import HAnyResidual
public import Q13NineProjectDec12

@[expose] public section

/-! Delete the isolated zero-rank class of a triangle-supported graph,
retaining every true positive rank, including all low positive points.
When q is even the target omission count is unchanged. -/
namespace Formal384b.FreeEar
open H11SinglePendant (actualHigh actualHighCard memHigh)
open H11Rank (degreeOn actualLinkEdges)
open Q13Nine (Corr pull degree_transfer rank_transfer choice_of_labels total_degree)
variable {n m : Nat}
set_option maxHeartbeats 230000

def values (G : Graph n) : Finset Nat := Finset.univ.image G.trianglesAt

theorem value_card (G : Graph n) : (values G).card = triangleValueCount G := by
  let L := (List.finRange n).map G.trianglesAt
  have eq : (distinctValues L).toFinset = values G := by
    ext t
    rw [List.mem_toFinset,mem_distinctValues]
    simp [L,values]
  rw [← eq,List.toFinset_card_of_nodup (distinctValues_nodup L)]
  rfl

theorem positive_cap (G : Graph n) (nz : ∀ x, G.trianglesAt x ≠ 0) :
    triangleValueCount G ≤ G.highCount + 1 := by
  let D := (actualHigh G).image G.trianglesAt
  have cover : values G ⊆ insert 1 D := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    by_cases hi : x ∈ actualHigh G
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr ⟨x,hi,rfl⟩))
    rw [memHigh] at hi
    have small := G.trianglesAt_le_one_of_degree_le_two x (by omega)
    have := nz x
    exact Finset.mem_insert.mpr (.inl (by omega))
  have b := (Finset.card_le_card cover).trans (Finset.card_insert_le 1 D)
  have c : D.card ≤ (actualHigh G).card := Finset.card_image_le
  rw [actualHighCard] at c
  rw [value_card] at b
  omega

def active (G : Graph n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => G.trianglesAt x ≠ 0)

theorem used (G : Graph n) (paid : Paid G) (x y : Fin n) (xy : G.adj x y = true) :
    y ∈ active G := by
  have pos : 0 < degreeOn G Finset.univ y :=
    Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(G.symm _ _).trans xy⟩⟩
  rw [← total_degree] at pos
  have := paid_rank G paid y
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem same_degree (G : Graph n) (paid : Paid G) (f : Fin m ↪ Fin n)
    (all : Corr f Finset.univ (active G)) (i : Fin m) :
    (pull G f).degree i = G.degree (f i) := by
  rw [total_degree,degree_transfer G f all,total_degree]
  unfold degreeOn
  congr 1
  ext y
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  · intro h
    have edge := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨used G paid _ _ edge,edge⟩

theorem same_rank (G : Graph n) (paid : Paid G) (f : Fin m ↪ Fin n)
    (all : Corr f Finset.univ (active G)) (i : Fin m) :
    (pull G f).trianglesAt i = G.trianglesAt (f i) := by
  have hi := (all _).mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [rank_transfer G f all,actualLinkEdges G (active G) _ hi
    (fun y _ e _ _ => used G paid _ y e)]

theorem same_high (G : Graph n) (paid : Paid G) (f : Fin m ↪ Fin n)
    (all : Corr f Finset.univ (active G)) : (pull G f).highCount = G.highCount := by
  rw [← actualHighCard,← actualHighCard]
  apply Finset.card_bij (fun i _ => f i)
  · intro i hi
    rw [memHigh,same_degree G paid f all] at hi
    exact (memHigh G _).mpr hi
  · exact fun _ _ _ _ e => f.injective e
  · intro y hy
    rw [memHigh] at hy
    have cost := paid_rank G paid y
    have live : y ∈ active G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    obtain ⟨i,_,rfl⟩ := (all y).mp live
    exact ⟨i,by rw [memHigh,same_degree G paid f all]; exact hy,rfl⟩

theorem erase_zero (G : Graph n) (paid : Paid G)
    (q : triangleValueCount G = G.highCount + 2)
    (f : Fin m ↪ Fin n) (all : Corr f Finset.univ (active G)) :
    triangleValueCount (pull G f) + 1 = triangleValueCount G ∧
    triangleValueCount (pull G f) = (pull G f).highCount + 1 ∧
    ∀ i, (pull G f).trianglesAt i ≠ 0 := by
  have nz (i : Fin m) : (pull G f).trianglesAt i ≠ 0 := by
    rw [same_rank G paid f all]
    exact (Finset.mem_filter.mp ((all _).mpr ⟨i,Finset.mem_univ _,rfl⟩)).2
  have cover : values G ⊆ insert 0 (values (pull G f)) := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    by_cases zero : G.trianglesAt x = 0
    · exact Finset.mem_insert.mpr (.inl zero)
    obtain ⟨i,_,rfl⟩ := (all x).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,same_rank G paid f all i⟩))
  have bound := (Finset.card_le_card cover).trans (Finset.card_insert_le 0 _)
  rw [value_card,value_card] at bound
  have cap := positive_cap _ nz
  have eq := same_high G paid f all
  exact ⟨by omega,by omega,nz⟩

theorem even_tight (G : Graph n) (paid : Paid G)
    (q : triangleValueCount G = G.highCount + 2)
    (even : triangleValueCount G % 2 = 0) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  obtain ⟨f,all⟩ := choice_of_labels (active G) rfl
  let J := pull G f
  obtain ⟨counts,one,nz⟩ := erase_zero G paid q f all
  have large (i) (hi : i ∈ actualHigh J) : 2 ≤ J.trianglesAt i := by
    have h := (memHigh J i).mp hi
    rw [same_degree G paid f all] at h
    have := paid_rank G paid (f i)
    rw [same_rank G paid f all]
    omega
  have small : ∃ i, J.degree i ≤ 2 := by
    by_contra no
    have full : actualHigh J = Finset.univ := by
      ext i
      simp only [memHigh,Finset.mem_univ,iff_true]
      by_contra notBig
      exact no ⟨i,by omega⟩
    have sz := actualHighCard J
    rw [full,Finset.card_univ,Fintype.card_fin] at sz
    have cap := triangleValueCount_le J
    change triangleValueCount J = J.highCount + 1 at one
    omega
  obtain ⟨a,low⟩ := small
  have win := positive J one large a low (nz a)
  obtain ⟨S,om,many⟩ := (target_iff_omittable J).mp win
  obtain ⟨T,ok,eq⟩ := HubImage.pull G J f (fun _ _ e => e) S om
  change triangleValueCount J + 1 = triangleValueCount G at counts
  exact (target_iff_omittable G).mpr ⟨T,ok,by omega⟩

theorem even_original (G : Graph n) (con : Connected G) (large : 2 ≤ triangleValueCount G)
    (even : triangleValueCount G % 2 = 0) :
    gammaTwo G ≤ n - (triangleValueCount G + 1)/2 := by
  apply reduce G con large
  intro J same tight paid
  exact even_tight J paid tight (by rw [same]; exact even)

#print axioms erase_zero
#print axioms even_tight
#print axioms even_original
end Formal384b.FreeEar
