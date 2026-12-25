module

public import Q13K7IntegratedAtlasAstraDec12

@[expose] public section
namespace Formal384b.K7Integrated
open K7BankIdMatch (Entry ok)
open K7AtlasCover (rowOK)

theorem noJobs (n : Nat) (targets : List Nat) : JobsOK n targets [] := by
  intro j h
  exact False.elim (List.not_mem_nil h)

theorem addJob {n old : Nat} {targets codes : List Nat} {tail : List (Nat × List Nat)}
    (head : rowOK n old targets codes = true)
    (rest : JobsOK n targets tail) : JobsOK n targets ((old,codes) :: tail) := by
  intro j hj
  rcases List.mem_cons.mp hj with eq | hx
  · subst j
    exact head
  · exact rest j hx

def GroupsOK (groups : List (List Entry)) : Prop := ∀ g ∈ groups, g.all ok = true

theorem noGroups : GroupsOK [] := by
  intro g h
  exact False.elim (List.not_mem_nil h)

theorem addGroup {g : List Entry} {tail : List (List Entry)}
    (head : g.all ok = true) (rest : GroupsOK tail) : GroupsOK (g :: tail) := by
  intro e he
  rcases List.mem_cons.mp he with eq | hx
  · subst e
    exact head
  · exact rest e hx
#print axioms addJob
#print axioms addGroup
end Formal384b.K7Integrated
