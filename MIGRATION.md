# Lean 4.37.1 port

The source ancestor is the independently rebuilt release
`shuo44345-hub/wowii-384b-proof@26bed06175449a587d8eba338254d859a3f31b8c`.
Original archive SHA-256:
`5841c5c3e40a052e430886c0b8f6b7570a24ec0e3757fc8f3bb4d313025e7dfd`.

The port preserves all 703 source modules and the exact public theorem.
701 legacy headers were adapted to the module system. In addition:

- `Formal384b/MaxCut.lean`: expose the formerly private directed-pair
  list, whose body is used in an exposed public definition.
- `H12OfficialLRAT.lean`: use the current Std CNF clause constructor
  and public satisfaction lemmas; preserve the statement and signed
  variable conversion.
- `H12Core1080Certificate.lean`: preserve the 19 exact ordered signed
  clauses and eight RUP actions. The original typed internal LRAT API was
  removed in Lean 4.37. Instead of changing any clause or accepting an
  external verdict, derive the same UNSAT statement directly in Lean:
  twelve positive units and six negative ternary clauses force all six
  variables in the positive disjunction to be false. The original RUP
  actions remain as provenance data.
- `Q13K7CountedAtlasData2Dec12.lean`: raise the recursion depth limit for
  the unchanged large literal.
- `Challenge.lean`: a separate Mathlib-only module, with the exact
  defining expressions and theorem header. The one deliberate hole in
  this challenge is not imported by the solution.

The source and Challenge built with Lean 4.37.1 and Mathlib
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The final theorem's axiom
report lists only `propext`, `Classical.choice`, and `Quot.sound`.
This local build does not replace the official Palomar preflight.
