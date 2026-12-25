module

public import H12TrimRegular

@[expose] public section

namespace Formal384b.H12Trim
open H11Rank (induced actualRank Supported degreeOn)
variable {n : Nat} {G : Graph n} {H : Finset (Fin n)}

/-- A separate thirteen-site comparison graph. It is not the full
    restricted graph: here we intentionally use exactly one external
    edge, incident with the selected original low vertex z. -/
def leafGraph (G : Graph n) (H : Finset (Fin n)) (s z : Fin n) : Graph n where
  adj x y := if x ∈ H ∧ y ∈ H then (restrict G H).adj x y
    else if (x = s ∧ y = z) ∨ (y = s ∧ x = z) then G.adj x y else false
  symm x y := by
    simp only [and_comm,or_comm,G.symm x y,(restrict G H).symm x y]
  loopless x := by simp [G.loopless,(restrict G H).loopless]

theorem leafSub (G : Graph n) (H : Finset (Fin n)) {s z u v : Fin n}
    (e : (leafGraph G H s z).adj u v = true) : G.adj u v = true := by
  simp only [leafGraph] at e
  split at e
  · exact original G H e
  · split at e
    · exact e
    · contradiction

theorem equalOn (F T : Graph n) (H : Finset (Fin n)) (x : Fin n) (hx : x ∈ H)
    (fs : Supported F H x) (ts : Supported T H x)
    (same : ∀ a ∈ H, ∀ b ∈ H, F.adj a b = T.adj a b) :
    F.trianglesAt x = T.trianglesAt x := by
  have eq : (induced F H).adj = (induced T H).adj := by
    funext a b
    by_cases ha : a ∈ H
    · by_cases hb : b ∈ H
      · simp [induced,ha,hb,same a ha b hb]
      · simp [induced,hb]
    · simp [induced,ha]
  rw [actualRank F H x hx fs,actualRank T H x hx ts]
  simp only [Graph.trianglesAt,eq]

theorem leafRank (A : Rigid G H) (s z x : Fin n) (hx : x ∈ H) :
    (induced (leafGraph G H s z) (insert z H)).trianglesAt x = G.trianglesAt x := by
  let F := induced (leafGraph G H s z) (insert z H)
  have sub {u v} (e : F.adj u v = true) : G.adj u v = true := by
    simp only [F,induced] at e
    split at e
    · exact leafSub G H e
    · contradiction
  have fs : Supported F H x :=
    fun y w a b c => A.sup x hx y w (sub a) (sub b) (sub c)
  refine (equalOn F (restrict G H) H x hx fs (A.restrictTo.sup x hx) ?_).trans
    (rank G H A.sup x)
  intro a ha b hb
  simp [F,induced,leafGraph,ha,hb]

theorem tipDegree (s z : Fin n) (hs : s ∈ H) (hz : z ∉ H)
    (sz : G.adj s z = true) : degreeOn (leafGraph G H s z) (insert z H) z = 1 := by
  have ne : z ≠ s := fun e => hz (e.symm ▸ hs)
  have eq : ((insert z H).filter (fun y => (leafGraph G H s z).adj z y = true)) = {s} := by
    ext y
    by_cases ys : y = s
    · subst y; simp [leafGraph,hz,hs,(G.symm z s).trans sz]
    · simp [leafGraph,hz,ne,ys]
  unfold degreeOn
  rw [eq,Finset.card_singleton]

theorem earDegree (A : Rigid G H) (s z x : Fin n) (hz : z ∉ H)
    (xh : x ∈ H) (xs : x ≠ s) (one : G.trianglesAt x = 1) :
    degreeOn (leafGraph G H s z) (insert z H) x = 2 := by
  have xz : x ≠ z := fun e => hz (e ▸ xh)
  have off : (leafGraph G H s z).adj x z = false := by simp [leafGraph,hz,xs,xz]
  have same : degreeOn (leafGraph G H s z) H x = degreeOn (restrict G H) H x := by
    apply congrArg Finset.card
    ext y
    by_cases yh : y ∈ H <;> simp [leafGraph,xh,yh]
  rw [H12Two.degInsert _ _ _ _ hz,off,same,A.atOne x xh one] <;> rfl

#print axioms Formal384b.H12Trim.leafSub
#print axioms Formal384b.H12Trim.leafRank
#print axioms Formal384b.H12Trim.tipDegree
#print axioms Formal384b.H12Trim.earDegree
end Formal384b.H12Trim
