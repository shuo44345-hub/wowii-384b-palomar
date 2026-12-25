module

public import Formal384b.Definitions
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Native six-keeper lifting from the three new site-law templates.
The only counting provider is the independently checked original 3+3
literal-marking theorem, 59adca63a80f4e35e4966024dcfa42758e4adf253d9178e8e19583382a647d74. -/
namespace Formal384b.Q13K7ActualMiddle
abbrev V := Fin 13
def mark (k : Finset V) : VertexSet 13 := fun x => decide (x∈k)
def pairNeighbor (G : Graph 13) (u : V) (K : Finset V) : Prop :=
  ∃ x∈K, ∃ y∈K, x≠y ∧ G.adj u x=true ∧ G.adj u y=true

theorem actual_six (G : Graph 13) (a b z v c d : V) (R K : Finset V)
    (ab : a≠b) (az : a≠z) (bz : b≠z)
    (covers : ∀ u : V, u∈({a,b,z} : Finset V) ∨ u=v ∨ u=c ∨ u=d ∨ u∈R)
    (ear : G.adj v a=true ∧ G.adj v b=true)
    (common : G.adj c a=true ∧ G.adj c b=true)
    (single : G.adj d a=true ∨ G.adj d b=true)
    (k3 : K.card=3) (apart : Disjoint ({a,b,z} : Finset V) K)
    (dguard : d∈K ∨ ∃ x∈K, G.adj d x=true)
    (rguard : ∀ i∈R, i∉K → pairNeighbor G i K)
    (keep : ∀ (F T : Finset V), Disjoint F T → F.card=3 → T.card=3 →
      TwoDominating G (mark (F∪T)) → ∃ S, Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6) :
    ∃ S, Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6 := by
  classical
  let F : Finset V := {a,b,z}
  have fa : a∈F := by simp [F]
  have fb : b∈F := by simp [F]
  have size : F.card=3 := by simp [F,ab,az,bz]
  have onF (i : V) (hi : i∈F) : mark (F∪K) i=true := by simp [mark,hi]
  have onK (i : V) (hi : i∈K) : mark (F∪K) i=true := by simp [mark,hi]
  apply keep F K apart size k3
  intro u notin
  have off : u∉F∪K := by simpa [mark] using notin
  have offK : u∉K := fun h => off (Finset.mem_union_right _ h)
  rcases covers u with base | hv | hc | hd | r
  · exact False.elim (off (Finset.mem_union_left _ base))
  · subst u
    exact ⟨a,b,ab,ear.1,ear.2,onF a fa,onF b fb⟩
  · subst u
    exact ⟨a,b,ab,common.1,common.2,onF a fa,onF b fb⟩
  · subst u
    rcases dguard with dk | ⟨x,hx,dx⟩
    · exact False.elim (offK dk)
    · have separate (y : V) (hy : y∈F) : y≠x := by
        intro eq
        exact Finset.disjoint_left.mp apart hy (by simpa only [eq] using hx)
      rcases single with da | db
      · exact ⟨a,x,separate a fa,da,dx,onF a fa,onK x hx⟩
      · exact ⟨b,x,separate b fb,db,dx,onF b fb,onK x hx⟩
  · obtain ⟨x,hx,y,hy,nxy,ux,uy⟩ := rguard u r offK
    exact ⟨x,y,nxy,ux,uy,onK x hx,onK y hy⟩

/-- Two bitwise successful neighbors in a true distinct keeper triple are
genuine neighbors of the same original vertex. -/
theorem two_of_three (G : Graph 13) (u x y w : V) (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (ok : ((G.adj u x && G.adj u y)||(G.adj u x && G.adj u w)||(G.adj u y && G.adj u w))=true) :
    pairNeighbor G u {x,y,w} := by
  simp only [Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with (h|h)|h
  · exact ⟨x,by simp,y,by simp,xy,h.1,h.2⟩
  · exact ⟨x,by simp,w,by simp,xw,h.1,h.2⟩
  · exact ⟨y,by simp,w,by simp,yw,h.1,h.2⟩


namespace Packed
abbrev M := Fin 128
def sites : List Nat := [0,1,2,3,4,5,6]
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
def triples : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
def bit (x : M) (i : Nat) := x.val.testBit i
def edge (A : List M) (i j : Nat) := bit (A[i]?.getD 0) j

def two (x y z : Bool) : Bool := (x&&y)||(x&&z)||(y&&z)
def pairOK (A : List M) (x : M) : Bool := pairs.any fun p => sites.all fun i =>
  (i==p.1)||(i==p.2)||two (bit x i) (edge A i p.1) (edge A i p.2)
def threeOK (A : List M) (d : M) : Bool := triples.any fun t =>
  (bit d t.1 || bit d t.2.1 || bit d t.2.2) && sites.all fun i =>
    (i==t.1)||(i==t.2.1)||(i==t.2.2)||two (edge A i t.1) (edge A i t.2.1) (edge A i t.2.2)
def goodC := pairOK
def goodD (A : List M) (d : M) : Bool := pairOK A d || threeOK A d



theorem pairFacts (p : Nat×Nat) (hp : p∈pairs) :
    p.1∈sites ∧ p.2∈sites ∧ p.1≠p.2 := by
  have table : pairs.all (fun q => decide (q.1∈sites ∧ q.2∈sites ∧ q.1≠q.2))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp table) p hp)
theorem tripleFacts (t : Nat×Nat×Nat) (ht : t∈triples) :
    t.1∈sites ∧ t.2.1∈sites ∧ t.2.2∈sites ∧
    t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 := by
  have table : triples.all (fun q => decide (q.1∈sites ∧ q.2.1∈sites ∧ q.2.2∈sites ∧
      q.1≠q.2.1 ∧ q.1≠q.2.2 ∧ q.2.1≠q.2.2))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp table) t ht)
end Packed
open Packed

theorem count_mark (D : Finset V) : cardinal (mark D)=D.card := by
  let L := (List.finRange 13).filter (mark D)
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange 13)
  have exactLabels : L.toFinset = D := by ext u; simp [L,mark]
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card exactLabels)

theorem count_real_six (G : Graph 13) (F T : Finset V) (apart : Disjoint F T)
    (f : F.card=3) (t : T.card=3) (dom : TwoDominating G (mark (F∪T))) :
    ∃ S, Omittable G S ∧ cardinal S=7 ∧ gammaTwo G ≤ 6 := by
  let D := mark (F∪T)
  have dc : cardinal D=6 := by
    change cardinal (mark (F∪T))=6
    rw [count_mark,Finset.card_union_of_disjoint apart,f,t]
  have legal := (twoDominating_complement_iff G D).mp dom
  have tot := cardinal_complement D
  have small := (gammaTwo_spec G).2 D dom
  exact ⟨complement D,legal,by omega,by omega⟩

structure Roster (G : Graph 13) where
  a : V
  b : V
  z : V
  v : V
  c : V
  d : V
  site : Nat → V
  ab : a≠b
  az : a≠z
  bz : b≠z
  cOff : c∉({a,b,z}:Finset V)
  dOff : d∉({a,b,z}:Finset V)
  siteOff : ∀i∈sites, site i∉({a,b,z}:Finset V)
  offC : ∀i∈sites, c≠site i
  offD : ∀i∈sites, d≠site i
  sep : ∀i∈sites, ∀j∈sites, i≠j → site i≠site j
  cover : ∀u:V, u∈({a,b,z}:Finset V) ∨ u=v ∨ u=c ∨ u=d ∨ ∃i∈sites, site i=u
  ear : G.adj v a=true ∧ G.adj v b=true
  common : G.adj c a=true ∧ G.adj c b=true
  single : G.adj d a=true ∨ G.adj d b=true
  dc : G.adj d c=true

namespace Roster
variable {G : Graph 13} (F : Roster G)
def sitesReal : Finset V := sites.toFinset.image F.site
theorem siteMap {u : V} : u∈F.sitesReal ↔ ∃i∈sites, F.site i=u := by
  simp [sitesReal]
theorem packedKeep (x y w : V) (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (xf : x∉({F.a,F.b,F.z}:Finset V)) (yf : y∉({F.a,F.b,F.z}:Finset V))
    (wf : w∉({F.a,F.b,F.z}:Finset V))
    (dg : F.d∈({x,y,w}:Finset V) ∨ ∃j∈({x,y,w}:Finset V),G.adj F.d j=true)
    (guard : ∀i∈sites, F.site i∉({x,y,w}:Finset V) →
      two (G.adj (F.site i) x) (G.adj (F.site i) y) (G.adj (F.site i) w)=true) :
    ∃ S,Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6 := by
  classical
  let K : Finset V := {x,y,w}
  have apart : Disjoint ({F.a,F.b,F.z}:Finset V) K := by
    apply Finset.disjoint_left.mpr
    intro u h1 h2
    rcases (show u=x ∨ u=y ∨ u=w by simpa [K] using h2) with rfl | rfl | rfl
    · exact xf h1
    · exact yf h1
    · exact wf h1
  apply actual_six G F.a F.b F.z F.v F.c F.d F.sitesReal K F.ab F.az F.bz _ F.ear F.common
    F.single (by simp [K,xy,xw,yw]) apart dg _ (count_real_six G)
  · intro u
    rcases F.cover u with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (F.siteMap.mpr h))))
  · intro u hu off
    obtain ⟨i,hi,rfl⟩ := F.siteMap.mp hu
    exact two_of_three G _ x y w xy xw yw (guard i hi off)

theorem pair_to_keepers (A : List M) (X : M) (x : V)
    (xo : x∉({F.a,F.b,F.z}:Finset V)) (dis : ∀i∈sites,x≠F.site i)
    (dx : x=F.d ∨ G.adj F.d x=true)
    (seen : ∀i∈sites, bit X i=G.adj (F.site i) x)
    (real : ∀i∈sites, ∀j∈sites, edge A i j=G.adj (F.site i) (F.site j))
    (ok : pairOK A X=true) :
    ∃ S,Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6 := by
  obtain ⟨⟨i,j⟩,p,win⟩ := List.any_eq_true.mp ok
  obtain ⟨hi,hj,ij⟩ := pairFacts (i,j) p
  apply F.packedKeep x (F.site i) (F.site j) (dis i hi) (dis j hj)
    (F.sep i hi j hj ij) xo (F.siteOff i hi) (F.siteOff j hj)
  · rcases dx with eq|adj
    · exact Or.inl (by simp [eq])
    · exact Or.inr ⟨x,by simp,adj⟩
  · intro k hk out
    have ki : k≠i := by rintro rfl; exact out (by simp)
    have kj : k≠j := by rintro rfl; exact out (by simp)
    have h := (List.all_eq_true.mp win) k hk
    simpa [ki,kj,seen k hk,real k hk i hi,real k hk j hj] using h

theorem three_to_keepers (A : List M) (D : M)
    (seen : ∀i∈sites, bit D i=G.adj F.d (F.site i))
    (real : ∀i∈sites, ∀j∈sites, edge A i j=G.adj (F.site i) (F.site j))
    (ok : threeOK A D=true) :
    ∃ S,Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6 := by
  obtain ⟨⟨i,j,k⟩,t,pr⟩ := List.any_eq_true.mp ok
  obtain ⟨hi,hj,hk,ij,ik,jk⟩ := tripleFacts (i,j,k) t
  have both := pr
  simp only [Bool.and_eq_true] at both
  apply F.packedKeep (F.site i) (F.site j) (F.site k) (F.sep _ hi _ hj ij)
    (F.sep _ hi _ hk ik) (F.sep _ hj _ hk jk) (F.siteOff _ hi) (F.siteOff _ hj) (F.siteOff _ hk)
  · right
    have hit := both.1
    simp only [Bool.or_eq_true] at hit
    rcases hit with (h|h)|h
    · exact ⟨F.site i,by simp,(by simpa only [seen i hi] using h)⟩
    · exact ⟨F.site j,by simp,(by simpa only [seen j hj] using h)⟩
    · exact ⟨F.site k,by simp,(by simpa only [seen k hk] using h)⟩
  · intro l hl out
    have li : l≠i := by rintro rfl; exact out (by simp)
    have lj : l≠j := by rintro rfl; exact out (by simp)
    have lk : l≠k := by rintro rfl; exact out (by simp)
    have h := (List.all_eq_true.mp both.2) l hl
    simpa [li,lj,lk,real l hl i hi,real l hl j hj,real l hl k hk] using h

theorem original_seven_of_packed_law (A : List M) (C D : M)
    (seenC : ∀i∈sites,bit C i=G.adj F.c (F.site i))
    (seenD : ∀i∈sites,bit D i=G.adj F.d (F.site i))
    (real : ∀i∈sites, ∀j∈sites,edge A i j=G.adj (F.site i) (F.site j))
    (law : goodC A C=true ∨ goodD A D=true) :
    ∃ S,Omittable G S ∧ cardinal S=7 ∧ gammaTwo G≤6 := by
  rcases law with hc | hr
  · exact F.pair_to_keepers A C F.c F.cOff F.offC (Or.inr F.dc)
      (fun i hi => (seenC i hi).trans (G.symm _ _)) real hc
  · simp only [goodD,Bool.or_eq_true] at hr
    rcases hr with hd | ht
    · exact F.pair_to_keepers A D F.d F.dOff F.offD (Or.inl rfl)
        (fun i hi => (seenD i hi).trans (G.symm _ _)) real hd
    · exact F.three_to_keepers A D seenD real ht
#print axioms original_seven_of_packed_law
end Roster
end Formal384b.Q13K7ActualMiddle
