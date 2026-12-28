# Two-domination and distinct local triangle counts (WOWII 384b)

**Lean 4.37.1 port of a separately developed proof; no claim to first solution.**
The original Lean 4.33.1 release was rebuilt from source by a third party.
The full Palomar preflight passed for [revision `269d4083`](https://github.com/shuo44345-hub/wowii-384b-palomar/actions/runs/51822388621).
That run verifies that snapshot only; it is not a registry entry or journal review.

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
and 2-domination studies bounds using other graph invariants. This submission records an independently developed proof, not priority for the
mathematical result or journal peer review.

## Earlier work on the same statement

- The [Sniper project’s dated 384b manuscript](https://github.com/FlareZ123/sniper/blob/e17a5a1fa21fb5f03c516ad24f956e99ce41f664/problems/wowii-384b-distinct-triangles-2domination/im-results/complete-candidate-agent35.md) describes a computer-assisted candidate for the same bound. Its December 4, 2026 commit labels it a complete candidate still awaiting independent verification.
- The [Asad-Shahab Lean development](https://github.com/Asad-Shahab/math-results/tree/0182dd24d64ba9b96297bfc5d2949c4e4ceb4d01/graffiti/384b) was committed December 7, 2026 (UTC). Its labelled-graph statement asks for an omission set with twice its size at least the number of distinct triangle counts. Taking the complement gives the same two-domination inequality. The source reports a Lean 4.10 proof; we have not rebuilt that archive.

These are earlier dated records, not a determination of who first proved the theorem. The distinct contribution documented here is our Lean development, its bridge to the published `SimpleGraph` statement, and the third-party source rebuild of the original release.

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
- [Third-party rebuild report in upstream PR #10928](https://github.com/google-deepmind/formal-conjectures/pull/10928): the PR author, `rosewei201796`, reports checking the archive SHA-256, rebuilding all 703 source modules and finding only the three standard axioms. [The upstream reviewer](https://github.com/google-deepmind/formal-conjectures/pull/10928#pullrequestreview-6453223389) confirmed the statement header and requested a registry link. These reports concern the original release; they do not certify the prose manuscript.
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

For each submission, use the full Palomar preflight on the exact public commit.
The earlier [passing workflow](https://github.com/shuo44345-hub/wowii-384b-palomar/actions/runs/51822388621) ran both profile resolution and verification
for `269d4083af6f26eab820c048b9976da947d97e7d`. The manuscript is cited, not republished.

## Licence

Lean source is Apache-2.0. See LICENSE and THIRD_PARTY_NOTICES.md.
