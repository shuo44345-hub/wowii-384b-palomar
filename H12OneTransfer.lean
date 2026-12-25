module

public import H12OnePhysical
public import H12TwoActual
public import H12PathKeeper

@[expose] public section

namespace Formal384b.H12One
open H12Two (Physical neigh internalSupport physicalHigh)
open H11Rank (degreeOn)
variable {n : Nat} {G : Graph n} {A : Physical G}

theorem Lone.seven (L : Lone A) (solve : ∀ F : Frame G, F.Target)
    (z : Fin n) (hz : z ∉ A.H) (sz : G.adj A.s z = true) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  obtain ⟨F,k,e,sa⟩ := L.toFrame
  obtain ⟨D,sub,sm,hit,paid⟩ := solve F
  have high : 5 ≤ F.K.card := by rw [F.size]; decide
  obtain ⟨B,db,bk,bc⟩ := Finset.exists_subsuperset_card_eq sub sm high
  have buddy : ∃ t ∈ B, G.adj A.s t = true := by
    rcases hit with h|h
    · exact ⟨F.a,db h,sa⟩
    · exact ⟨F.e,db h,by rw [e]; exact L.se⟩
  have inc : B ⊆ A.H.erase A.s := by rw [k] at bk; exact bk
  refine H12ZeroCubicFiniteTransferDec12.sevenFromActualFive G A.H B A.s z
    A.hs A.twelve hz sz bc inc buddy ?_
  intro x hx off
  have fk : x ∈ F.K := by rw [k]; exact hx
  have low : 1 < (neigh G x D).card := paid x fk (fun h => off (db h))
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp low
  obtain ⟨ud,xu⟩ := Finset.mem_filter.mp hu
  obtain ⟨vd,xv⟩ := Finset.mem_filter.mp hv
  exact ⟨u,db ud,v,db vd,ne,xu,xv⟩

/-- The three cases are expressed with one common physical record.
    The zero case calls the SAT-free split proof, the two-case the
    direct 40/71 count, and only the single case needs the supplied cut. -/
theorem allPhysical (A : Physical G) (solve : ∀ F : Frame G, F.Target)
    (pos : 0 < G.trianglesAt A.s) (z : Fin n) (hz : z ∉ A.H)
    (sz : G.adj A.s z = true) :
    ∃ O : VertexSet n, Omittable G O ∧ cardinal O = 7 ∧ gammaTwo G ≤ n - 7 := by
  by_cases first : ∃ x ∈ A.H.erase A.s, G.adj A.s x = true ∧ degreeOn G A.H x = 3
  · obtain ⟨x,hx,sx,cx⟩ := first
    by_cases second : ∃ y ∈ A.H.erase A.s, G.adj A.s y = true ∧ degreeOn G A.H y = 3 ∧ x ≠ y
    · obtain ⟨y,hy,sy,cy,ne⟩ := second
      exact A.sevenOfTwo x y hx hy ne sx sy cx cy
    have unique (y) (hy : y ∈ A.H.erase A.s) (sy : G.adj A.s y = true)
        (cy : degreeOn G A.H y = 3) : y = x := by
      by_contra yx
      exact second ⟨y,hy,sy,cy,Ne.symm yx⟩
    let L : Lone A := ⟨x,hx,sx,cx,unique⟩
    exact L.seven solve z hz sz
  · have no (x) (hx : x ∈ A.H.erase A.s) (sx : G.adj A.s x = true) :
        degreeOn G A.H x ≠ 3 := fun cx => first ⟨x,hx,sx,cx⟩
    have inj : Set.InjOn G.trianglesAt (↑(H12Hub.link G A.H A.s) : Set (Fin n)) := by
      intro a ha b hb same
      exact A.inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 same
    exact H12MergedOriginal.sevenByLink EdgeSplit.finiteKeeper G A.H A.s z A.hs A.twelve hz sz
      pos inj (A.sup A.s A.hs) (fun x hx => A.sup x (Finset.mem_filter.mp hx).1)
      (H12ZeroStructure.residualDegree G A.H A.s A.hs A.floor no)

theorem allActual (G : Graph n) (solve : ∀ F : Frame G, F.Target) (s z : Fin n)
    (high : G.highCount = 12) (hs : 3 ≤ G.degree s) (hz : G.degree z ≤ 2)
    (sz : G.adj s z = true) (q : 13 ≤ triangleValueCount G)
    (zero : ∀ v, G.degree v ≤ 2 → G.trianglesAt v = 0)
    (only : ∀ a, 3 ≤ G.degree a → ∀ b, G.degree b ≤ 2 → G.adj a b = true → a = s)
    (edge : internalSupport G) :
    (∃ D : VertexSet n, TwoDominating G D ∧ cardinal D = n - 7) ∧
    gammaTwo G ≤ n - (triangleValueCount G + 1) / 2 := by
  let A := physicalHigh G s high hs q zero only edge
  have low (v) (hv : v ∉ A.H) : G.degree v ≤ 2 := by
    change v ∉ H11SinglePendant.actualHigh G at hv
    rw [H11SinglePendant.memHigh] at hv
    omega
  have off : z ∉ A.H := by
    intro h
    have large : 3 ≤ G.degree z := (H11SinglePendant.memHigh G z).mp h
    omega
  have none (v) (hv : v ∉ A.H) := zero v (low _ hv)
  have pos := (H12ZeroStructure.positiveRanks G A.H (by rw [A.twelve]; exact q) none).2 A.s A.hs
  obtain ⟨O,ok,card,bound⟩ := allPhysical A solve pos z off sz
  have cap := H12Bare.count_le G A.H none
  rw [A.twelve] at cap
  have comp := cardinal_complement O
  exact ⟨⟨complement O,(omittable_complement_iff G O).mp ok,by omega⟩,by omega⟩

#print axioms Formal384b.H12One.Lone.seven
#print axioms Formal384b.H12One.allPhysical
#print axioms Formal384b.H12One.allActual
end Formal384b.H12One
