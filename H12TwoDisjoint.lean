module

public import H12TwoRows

@[expose] public section

namespace Formal384b.H12Two
open H11Rank (degreeOn)
variable {n : Nat} {G : Graph n}

def Frame.W (F : Frame G) := F.U \ (F.P ∪ F.R)

theorem Frame.rem (F : Frame G) (v : Fin n) :
    v ∈ F.W ↔ v ∈ F.U ∧ v ∉ F.P ∧ v ∉ F.R := by simp [Frame.W]

theorem Frame.five (F : Frame G) (d : Disjoint F.P F.R) : F.W.card = 5 := by
  have sub : F.P ∪ F.R ⊆ F.U := Finset.union_subset F.ps F.rs
  rw [Frame.W,Finset.card_sdiff_of_subset sub,F.nine,Finset.card_union_of_disjoint d,F.twoP,F.twoR]

theorem Frame.split (F : Frame G) (d : Disjoint F.P F.R) (v : Fin n) :
    degreeOn G F.U v = degreeOn G F.P v + degreeOn G F.R v + degreeOn G F.W v := by
  have sub : F.P ∪ F.R ⊆ F.U := Finset.union_subset F.ps F.rs
  have sep : Disjoint (F.P ∪ F.R) F.W := Finset.disjoint_sdiff
  have eq : (F.P ∪ F.R) ∪ F.W = F.U := Finset.union_sdiff_of_subset sub
  rw [← degUnion _ _ _ _ d,← degUnion _ _ _ _ sep,eq]

def Frame.pool (F : Frame G) := menu F.P F.R F.W

theorem Frame.forty (F : Frame G) (d : Disjoint F.P F.R) : F.pool.card = 40 := by
  rw [Frame.pool,menu,Finset.card_product,Finset.card_product,Finset.card_powersetCard,
    F.twoP,F.twoR,F.five d]
  decide

theorem Frame.choice (F : Frame G) (d : Disjoint F.P F.R) (a : Pick n) (ha : a ∈ F.pool) :
    chosen a ⊆ F.U ∧ (chosen a).card = 4 ∧ a.1.1 ∈ F.P ∧ a.1.2 ∈ F.R ∧
      a.1.1 ∈ chosen a ∧ a.1.2 ∈ chosen a ∧
      ∀ v, (G.adj v F.s).toNat + degreeOn G (chosen a) v = chargeAt G v (G.adj v F.s) a := by
  obtain ⟨⟨p,r⟩,T⟩ := a
  obtain ⟨pr,t⟩ := Finset.mem_product.mp ha
  obtain ⟨hp,hr⟩ := Finset.mem_product.mp pr
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp t
  have ne : p ≠ r := fun e => Finset.disjoint_left.mp d hp (e.symm ▸ hr)
  have off : r ∉ T := fun h => ((F.rem r).mp (sub h)).2.2 hr
  have out : p ∉ insert r T := fun h =>
    (Finset.mem_insert.mp h).elim ne (fun m => ((F.rem p).mp (sub m)).2.1 hp)
  refine ⟨?_,?_,hp,hr,by simp [chosen],by simp [chosen],?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with e|h
    · exact e.symm ▸ F.ps hp
    rcases Finset.mem_insert.mp h with e|m
    · exact e.symm ▸ F.rs hr
    exact ((F.rem v).mp (sub m)).1
  · simp only [chosen,Finset.card_insert_of_notMem out,Finset.card_insert_of_notMem off,sz]
  · intro v
    simp only [chosen,chargeAt,degInsert G v p _ out,degInsert G v r _ off,Nat.add_assoc]

def Frame.bad (F : Frame G) (x : Fin n) :=
  F.pool.filter (fun a => x ∉ chosen a ∧ chargeAt G x (G.adj x F.s) a < 2)

theorem Frame.singleW (F : Frame G) (d : Disjoint F.P F.R) (x : Fin n) (xw : x ∈ F.W) :
    (F.bad x).card ≤ 3 + (if F.d x = 4 then 4 else 0) := by
  let V := F.W.erase x
  have four : V.card = 4 := by rw [Finset.card_erase_of_mem xw,F.five d]
  obtain ⟨xu,xp,xr⟩ := (F.rem x).mp xw
  have eq : F.d x =
      (G.adj x F.s).toNat + degreeOn G F.P x + degreeOn G F.R x + degreeOn G V x := by
    simp [Frame.d,weight,xp,xr,V,degErase,F.split d x,Nat.add_assoc]
  have low : 4 ≤ F.d x := F.floor _ xu
  rw [eq] at low ⊢
  have ip : degreeOn G F.P x < 3 := by have u := degBound G x F.P; have v := F.twoP; omega
  have ir : degreeOn G F.R x < 3 := by have u := degBound G x F.R; have v := F.twoR; omega
  have iv : degreeOn G V x < 5 := by have u := degBound G x V; omega
  refine le_trans ?_ (disjointRow (G.adj x F.s) ⟨_,ip⟩ ⟨_,ir⟩ ⟨_,iv⟩ low)
  refine le_trans (Finset.card_le_card ?_) (twoRowCover G x F.P F.R V F.twoP F.twoR four _)
  intro a ha
  obtain ⟨pool,off,cost⟩ := Finset.mem_filter.mp ha
  obtain ⟨pr,t⟩ := Finset.mem_product.mp pool
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp t
  have absent : x ∉ a.2 := fun h => off (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨pr,Finset.mem_powersetCard.mpr
    ⟨Finset.subset_erase.mpr ⟨sub,absent⟩,sz⟩⟩,cost⟩

#print axioms Formal384b.H12Two.Frame.forty
#print axioms Formal384b.H12Two.Frame.choice
#print axioms Formal384b.H12Two.Frame.singleW
end Formal384b.H12Two
