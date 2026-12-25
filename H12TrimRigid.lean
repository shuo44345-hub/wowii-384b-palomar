module

public import H12Trim

@[expose] public section

namespace Formal384b.H12Trim
open H11Rank (degreeOn Supported edgeCount degreeProduct actualLinkEdges edgeInsert)
open H12Two (neigh degErase)
variable {n : Nat} {G : Graph n} {H : Finset (Fin n)}

/-- Actual ranks are positive, supported and pairwise distinct on H. -/
structure Rigid (G : Graph n) (H : Finset (Fin n)) : Prop where
  sup : ∀ x ∈ H, Supported G H x
  inj : Set.InjOn G.trianglesAt (↑H : Set (Fin n))
  pos : ∀ x ∈ H, 0 < G.trianglesAt x

def Closed (G : Graph n) (H B : Finset (Fin n)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ H, G.adj x y = true → y ∈ B

theorem Rigid.part (A : Rigid G H) (B : Finset (Fin n)) (sub : B ⊆ H)
    (closed : Closed G H B) : Rigid G B where
  sup := by
    intro x hx y z xy xz yz
    exact closed x hx y (A.sup x (sub hx) y z xy xz yz) xy
  inj := by
    intro x hx y hy same
    exact A.inj (sub hx) (sub hy) same
  pos := fun x hx => A.pos x (sub hx)

theorem strictDegree (G : Graph n) (H : Finset (Fin n)) (x : Fin n) (hx : x ∈ H) :
    degreeOn G H x ≤ H.card - 1 := by
  rw [← degErase G x H,← Finset.card_erase_of_mem hx]
  exact H12Two.degBound G x _

theorem Rigid.full (A : Rigid G H) (x : Fin n) (hx : x ∈ H)
    (all : degreeOn G H x = H.card - 1) :
    edgeCount G H = G.trianglesAt x + (H.card-1) := by
  have eq : neigh G x H = H.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨yh,xy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨Ne.symm (H12Two.edgeNe G xy),yh⟩
    · rw [Finset.card_erase_of_mem hx,H12Two.sizeNeigh,all]
  have r : G.trianglesAt x = edgeCount G (neigh G x H) :=
    actualLinkEdges G H x hx (A.sup x hx)
  have e := edgeInsert G (H.erase x) x (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hx,degErase,all,← eq,← r] at e
  exact e

/-- A nonempty block of order at most five would have too few distinct
    positive ranks. A full-degree site gets one special slot; any two such
    sites have the same true rank by deleting their incident stars. -/
theorem Rigid.six (A : Rigid G H) (non : H.Nonempty) : 6 ≤ H.card := by
  obtain ⟨v,hv⟩ := non
  have hp := A.pos v hv
  have deg := strictDegree G H v hv
  have cap := degreeProduct G H v hv (A.sup v hv)
  have three : 3 ≤ H.card := by
    by_contra small
    have z : degreeOn G H v - 1 = 0 := by omega
    rw [z,Nat.mul_zero] at cap
    omega
  let k := (H.card - 2) * (H.card - 3) / 2
  let code := fun x => if degreeOn G H x = H.card - 1 then k else G.trianglesAt x - 1
  have below (x) (hx : x ∈ H) (nf : degreeOn G H x ≠ H.card - 1) :
      G.trianglesAt x - 1 < k := by
    have upper := strictDegree G H x hx
    have r := degreeProduct G H x hx (A.sup x hx)
    have cmp : degreeOn G H x * (degreeOn G H x - 1) ≤
        (H.card-2)*(H.card-3) := Nat.mul_le_mul (by omega) (by omega)
    have p := A.pos x hx
    unfold k
    omega
  have mono : Set.InjOn code (↑H : Set (Fin n)) := by
    intro x hx y hy same
    apply A.inj hx hy
    unfold code at same
    split at same <;> rename_i ex <;> split at same <;> rename_i ey
    · have fx := A.full x hx ex
      have fy := A.full y hy ey
      omega
    · have t := below y hy ey
      omega
    · have t := below x hx ex
      omega
    · have px := A.pos x hx
      have py := A.pos y hy
      omega
  have sub : H.image code ⊆ Finset.range (k+1) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr
    unfold code
    split
    · omega
    · rename_i h; have t := below x hx h; omega
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn mono,Finset.card_range] at bound
  by_contra small
  have test : ∀ m : Fin 6, 3 ≤ m.val → (m.val-2)*(m.val-3)/2+1 < m.val := by decide
  exact (not_lt_of_ge bound) (test ⟨H.card,by omega⟩ three)

theorem Rigid.smallRank (A : Rigid G H) (six : H.card = 6)
    (x : Fin n) (hx : x ∈ H) : G.trianglesAt x ≤ 10 := by
  have up := strictDegree G H x hx
  have prod := degreeProduct G H x hx (A.sup x hx)
  have cmp : degreeOn G H x * (degreeOn G H x - 1) ≤ 5 * 4 :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

#print axioms Formal384b.H12Trim.Rigid.six
#print axioms Formal384b.H12Trim.Rigid.smallRank
end Formal384b.H12Trim
