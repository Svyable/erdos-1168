# Erdős 1168 — conditional negative partition relations and transversal thresholds

**Selected Comparator configuration: five conditional negative partition relations plus fifteen local ZFC transversal, packing, factorization, and localization results — 20 theorems and 15 definitions in `comparator.json`.**

This repository formalizes the known negative pair partition relation
at ℵ_(ω+1), assuming GCH, from Erdős, Hajnal and Rado (1965).
It does not resolve the unconditional ZFC question in [Erdős 1168](https://www.erdosproblems.com/1168)
or the corrected triple relation in [Erdős 1218](https://www.erdosproblems.com/1218).

## Exact target

```lean
theorem Erdos1168.erdos_1168.variants.under_GCH (hGCH : GCH) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))
```

Matches [Formal Conjectures at 74e67e9](https://github.com/google-deepmind/formal-conjectures/blob/74e67e9e4ae8a0ed75c27b24738b998387477332/FormalConjectures/ErdosProblems/1168.lean).
The two referenced definitions are separately compared by Comparator.
The standalone Solution transports the original universe-zero proof to the universe-polymorphic upstream type; this bridge is independently checked in CI.
GCH is an explicit hypothesis, not a new axiom.

## Additional conditional results

Four further hypotheses each suffice for the same negative relation, and all five conditional variants are in the selected Comparator configuration:

- `under_local_power_eq`: the single local equality 2^ℵ_ω = ℵ_(ω+1), without global GCH;
- `under_stick`: the stick hypothesis at ℵ_ω, a specialization of [Garti–Hayut–Shelah, Theorem 3.3](https://arxiv.org/abs/2502.16625);
- `under_large_continuum`: ℵ_(ω+1) ≤ 2^ℵ_0, by the first-difference coloring of binary codes;
- `under_stick_or_large_continuum`: the disjunction of the stick and large-continuum hypotheses.

No new mathematics or unconditional solution is claimed for these classical/source-based variants.

## Exact countable transversal threshold

For every infinite cardinal μ, the universal positive-transversal property
for countably many pairwise disjoint blocks, each of size at least κ,
with at most μ backward zero-neighbors per earlier block, holds if and
only if κ > μ⁺. Thus μ⁺⁺ is the least sufficient uniform lower bound.

The upper direction uses the existing free-transversal theorem.
For κ ≤ μ⁺, blocks of size μ⁺ on an initial ordinal give a counterexample:
a positive transversal would produce an infinite strictly decreasing
ordinal sequence. This is a local ZFC result, not a resolution of either
parent Erdős problem, and no mathematical priority is asserted.

The independent Mathlib-only Challenge states `CountableTransversalProperty`
and `countable_transversal_iff`. This is one of the fifteen local ZFC results
in the selected Comparator configuration (see the directional-threshold
section below for the full list). See
[the construction and scope](research/transversal-sharpness.md).

## Layout and evidence

- Challenge.lean: independent Mathlib-only statement.
- Solution.lean: proved wrapper matching the exact upstream declaration.
- Erdos1218/EHR1168.lean: the 434-line proof, adapted from the supplied research bundle (commit 0199b3af540eeb5fd845db008a6f0bdede549d44, blob cc1d4276ada30691a7e9311a33810ce2bf2ecd19). It is **not** byte-for-byte identical: the submitted file is blob 0a58967bc1f274ae7b5cc4bd0e17e8415e13399b, and the only difference from the bundle blob is adding the `noncomputable` keyword to the definition of `backOf` (one line, +14 bytes). No proof step, statement, or other line was changed.
- Erdos1218/FCDefs.lean: Apache-2.0 definition bodies from Formal Conjectures, preserved from that bundle.
- comparator.json: exact declaration and definition names, standard three axioms.
- formalization.yaml: source, authorship, scope, automation, and limitations.

Palomar mechanical verification passed for the selected Comparator configuration at submitted commit `207a91a28e961b3668079cfafd2054af4682f29d` (verification success recorded 2026-12-12), covering all 20 theorems and 15 definitions named in `comparator.json` — the five conditional variants and the fifteen local ZFC results — with only the standard three axioms permitted. Earlier candidate snapshots (for example the GCH-only snapshot `14b3cdc7d803a143e762a5b6d96f5e2f280aff98` and intermediate three-variant descriptions) are historical and do not describe the selected configuration. Two deprecated tactic-name warnings occur in the original proof. Challenge intentionally contains statement-only sorries; Solution must not depend on sorryAx or any custom axiom.

## Reproduce

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

Comparator requires bubblewrap and the bundled independent kernels. CI runs build and Comparator on the submission branch.

## Credits and scope

The mathematics is classical: [EHR65](https://doi.org/10.1007/BF01886396).
The supplied proof credits [Ian Qvist's prior Lean proof, PR #3357](https://github.com/lefttosolve2/open-math-agents/pull/3357) (head cd327916891d07f63014969bb94386fb16dfb99b).
Both source and target repositories currently report Apache-2.0, but a full comparison of the exact historical revision and license remains pending. The supplied file describes its free-transversal proof as independently implemented; this has not been independently established. No priority claim is made. See NOTICE.

## Registry and upstream

Submitted to Palomar at commit `207a91a28e961b3668079cfafd2054af4682f29d`;
mechanical verification passed and automated editorial review found no blocking
problems (2026-12-12). Any README-only refinement after that commit does not
change the Lean sources or Comparator configuration, but registration should
use whichever exact commit is finally confirmed. Once registered, open a small
Formal Conjectures PR adding the real Palomar link to the GCH variant only;
leave the open main theorem unchanged. See [CONTRIBUTION-PIPELINE.md](CONTRIBUTION-PIPELINE.md).

## Directional thresholds, packing, factorization, localization

The selected Comparator configuration also checks exact local ZFC directional thresholds
for general infinite block counts (exactly θ blocks indexed by the initial
ordinal of θ: backward-only, forward with or without added backward bounds,
and combined asymmetric bounds), ordered thresholds over well-ordered
families of at most μ blocks (including uncountable families when μ is
uncountable), transversal packing (κ pairwise disjoint positive transversals
at the same exact threshold, blocks allowed to overlap), extension of
compatible partial positive transversals (every index has fewer than κ
predecessors; both directional bounds below κ), factorization into
independent transversals (at most κ blocks indexed by an initial ordinal,
each of size exactly κ; both directional bounds below κ), disjoint cardinal
refinement, and a finite-successor slalom localization criterion. See
[the ordered transversal dichotomy](research/ordered-transversal-dichotomy.md).
These are companion ZFC results, not Erdős problem statements; no change to
Erdős problem status, and the unconditional problem remains open.

Attribution for the local power equality variant: EHR65 is the original
1965 source of the classical negative relation; EHMR84 (Erdős–Hajnal–Máté–Rado,
*Combinatorial set theory: partition relations for cardinals*, North-Holland,
1984) is the monograph form cited by Garti–Hayut–Shelah (Theorem 0.1) for the
stronger singular-cardinal statement 2^λ = λ⁺, specialized here to
λ = ℵ_ω. The monograph chapter was not directly accessed in preparing this
package; theorem numbering is reported via Garti–Hayut–Shelah.

PR #5 supplies the ordinal counterexample construction formalized/adapted
for the necessary direction of the exact countable threshold; it is a
construction source for this submission, not merely background.
