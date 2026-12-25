# Two-domination and distinct local triangle counts (WOWII 384b)

**BUILD-VERIFIED PORT — official Palomar preflight pending.**
The original proof is an independently replayed Lean 4.33.1 release; this
port builds with Lean 4.37.1 and retains the original statement.

## Mathematical claim

Let G be any finite connected simple graph of order n > 2. For a vertex v,
let tau(v) be the number of 3-cliques of G containing v, and let q be the
number of distinct values of tau(v) (zero is included if realized). A set D
is two-dominating if every vertex outside D has two distinct adjacent
vertices in D. There is no condition on vertices in D. The minimum size
of D is gamma_2(G). We prove gamma_2(G) <= floor(n - q/2), equivalently
n - ceil(q/2). This is the exact assertion of WOWII Conjecture 384b.

The problem is an upper bound relating local triangle structure to a global
domination invariant. It is relevant to graph theorists researching dominating
sets, extremal graph parameters and computer-generated Graffiti conjectures.
The collection itself identifies the problem; related work on Graffiti.pc
and 2-domination studies bounds using other graph invariants. We claim no
independent literature-wide priority and do not claim journal peer review.

## Proof architecture in the original development

An omission set is a complement of a two-dominating set: each omitted vertex
has two distinct neighbours that remain. Maximum cuts give large omission
sets among vertices of degree at least three. When the cut bound alone is
insufficient, local triangle counts force restrictions on exceptional
configurations; unsupported edges can be removed while preserving triangle
counts. The paper describes a uniform argument for q >= 15 and two finite
lemmas addressing smaller cases. The finite witness catalogues are checked
by Lean via coverage and soundness proofs; a solver verdict or the correctness
of a certificate generator is not a premise of the final theorem.

See the original modules HEvenReserveDec12, HAnyEarReduceDec12,
HAnyEarFinalDec12, HSmallCheckDec12, HSmallSoundDec12, HSmallModelDec12,
HSmallElevenClosedDec12, Q13CompleteDec12 and HAnchorCloseDec12. The final
labelled theorem Formal384b.conjecture384b is assembled in HAnchorFinishDec12.
The graph bridge H384UpstreamBridgeDec12 transports labelled adjacency,
connectedness, omitted sets and triangle spectra through a bijection with
Fin n and converts the integer floor. H384UpstreamFinishDec12 proves
WrittenOnTheWallII.GraphConjecture384b.conjecture384b directly with that bridge.
The original open problem declaration is not imported.

Challenge.lean gives the same theorem header and duplicates the exact public
mathematical defining expressions from the pinned upstream files, with only
Mathlib imports. Comparator selects this Challenge and the original public
endpoint as its Solution module; it must verify that their elaborated
environments agree and the proof uses only the three permitted axioms.
No additional result or stronger novelty claim is made.

## Sources and evidence

- Problem: Ermelinda DeLaVina, [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), #384b.
- [Pinned upstream theorem](https://github.com/google-deepmind/formal-conjectures/blob/d688c5f4847c89d25c2415fbc05ba7e3eab68222/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean).
- [Original source repository](https://github.com/shuo44345-hub/wowii-384b-proof/tree/26bed06175449a587d8eba338254d859a3f31b8c).
- [Associated unsigned manuscript (23 pages)](https://github.com/shuo44345-hub/wowii-384b-proof/blob/26bed06175449a587d8eba338254d859a3f31b8c/paper/TwoDomination384b.pdf), cited only; manuscript licence is separate.
- [Original rebuild report](https://github.com/shuo44345-hub/wowii-384b-proof/blob/26bed06175449a587d8eba338254d859a3f31b8c/proof/REBUILD.md): 703/703 local modules.
- [Independent upstream review](https://github.com/google-deepmind/formal-conjectures/pull/10928): reported archive SHA-256 verification, independent clean build, exact statement alignment, and standard axioms only. PR not merged as of 2026-12-25.
- E. DeLaViña, C. E. Larson, R. Pepper and B. Waller, [Graffiti.pc on the 2-domination number of a graph](https://www.uhd.edu/documents/academics/sciences/gpcon2-dominmay17.pdf), background, not claimed as a proof dependency.

AI-assisted work is disclosed in formalization.yaml. The original release
credits Astra for mathematical arguments, formalization, manuscript and
verification. Shuo Chen is the confirmed human author and responsible maintainer; exact
original model versions and settings were not recorded.

## Building the port

Use Lean 4.37.1 and Mathlib
58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, as pinned in the Lake manifest.
All 703 solution source modules and the independent Challenge built locally.
The final theorem depends only on propext, Classical.choice and Quot.sound.
See MIGRATION.md for the four compatibility edits beyond mechanical headers.

```sh
lake build WOWII384bProof
lake build Challenge
lake env lean H384UpstreamFinishDec12.lean
```

Run the official full Palomar preflight on the fixed public commit before
submission. The accompanying private evidence package preserves the original
release checksums; the reserved manuscript is cited, not republished.

## Licence

Lean source is Apache-2.0. See LICENSE and THIRD_PARTY_NOTICES.md.
