module

public import Formal384b.Definitions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Formal384b.K7RosterPermutation
abbrev V := Fin 13
def sites : List Nat := [0,1,2,3,4,5,6]

/-- Thirteen actual vertices covered by exactly thirteen entries. Thus the
rank identity may place a,b,z,v,c,d first without comparing original
numeric vertex labels or adding a permutation as a real graph property. -/
theorem actual_roster_perm (a b z v c d : V) (site : Nat→V)
    (cover : ∀u:V, u∈({a,b,z}:Finset V) ∨ u=v ∨ u=c ∨ u=d ∨ ∃i∈sites,site i=u) :
    (List.finRange 13).Perm ([a,b,z,v,c,d] ++ sites.map site) := by
  classical
  let L : List V := [a,b,z,v,c,d] ++ sites.map site
  have all (u : V) : u∈L := by
    rcases cover u with h|hv|hc|hd|⟨i,hi,eq⟩
    · rcases (show u=a ∨ u=b ∨ u=z by simpa using h) with rfl|rfl|rfl <;> simp [L]
    · simp [L,hv]
    · simp [L,hc]
    · simp [L,hd]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,eq⟩)
  have full : L.toFinset = Finset.univ := by ext u; simp [all u]
  have size : L.toFinset.card = L.length := by rw [full]; simp [L,sites]
  have ndm : (L : Multiset V).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp size
  have nd : L.Nodup := by simpa using ndm
  have mem (u : V) : u∈List.finRange 13 ↔ u∈L := by simp [all u]
  change (List.finRange 13).Perm L
  first
  | exact List.Perm.of_nodup_nodup (List.nodup_finRange 13) nd mem
  | exact (List.perm_ext_iff_of_nodup (List.nodup_finRange 13) nd).mpr mem
  | exact (List.Perm.ext_iff_of_nodup (List.nodup_finRange 13) nd).mpr mem
  | apply Quotient.exact
    have fs : (List.finRange 13).toFinset=L.toFinset := by ext u; simp [all u]
    have ndf : ((List.finRange 13 : List V) : Multiset V).Nodup := by
      exact List.nodup_finRange 13
    calc
      _ = ((List.finRange 13 : List V) : Multiset V).dedup := (Multiset.dedup_eq_self.mpr ndf).symm
      _ = (L : Multiset V).dedup := congrArg Finset.val fs
      _ = _ := Multiset.dedup_eq_self.mpr ndm
#print axioms actual_roster_perm
end Formal384b.K7RosterPermutation
