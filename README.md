# Erdős 1168 — the classical GCH variant

**Expanded research snapshot: three conditional partition relations and an exact local transversal threshold. Candidate revisions require fresh independent comparison.**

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

The local power equality and stick-family hypotheses each suffice for the negative relation. The latter is a specialization of [Garti–Hayut–Shelah, Theorem 3.3](https://arxiv.org/abs/2502.16625). Both proof modules built with standard axioms at `4ea2a0d6a58e9a896a99ececc4e50aa074c3f116`; the expanded Comparator now checks both additional universe-polymorphic statements and the independent stick definition. The previously verified GCH-only snapshot remains `14b3cdc7d803a143e762a5b6d96f5e2f280aff98`. No new mathematics or unconditional solution is claimed.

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
and `countable_transversal_iff`; Comparator is configured to compare both
in addition to the three existing conditional variants. See
[the construction and scope](research/transversal-sharpness.md).
The threshold candidate requires fresh CI and registry preflight.

## Layout and evidence

- Challenge.lean: independent Mathlib-only statement.
- Solution.lean: proved wrapper matching the exact upstream declaration.
- Erdos1218/EHR1168.lean: the 434-line proof, preserved byte for byte from the supplied research bundle (commit 0199b3af540eeb5fd845db008a6f0bdede549d44, blob cc1d4276ada30691a7e9311a33810ce2bf2ecd19).
- Erdos1218/FCDefs.lean: Apache-2.0 definition bodies from Formal Conjectures, preserved from that bundle.
- comparator.json: exact declaration and definition names, standard three axioms.
- formalization.yaml: source, authorship, scope, automation, and limitations.

The supplied archive reports a successful Lean 4.35.0-rc2 build and standard axioms for its proof. Separately, the eight local sharpness declarations and existing Comparator targets passed CI at `b860f441cc42ca6ec8dc54164538dd6d09085c04`; that evidence does not certify the new threshold candidate. Two deprecated tactic-name warnings occur in the original proof. They are not changed in this extraction. Challenge intentionally contains a statement-only sorry; Solution must not depend on sorryAx or any custom axiom.

## Reproduce

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

Comparator requires bubblewrap and the bundled independent kernels. CI runs build and Comparator on the candidate branch. Do not submit until both succeed and the exact proof provenance has been checked.

## Credits and scope

The mathematics is classical: [EHR65](https://doi.org/10.1007/BF01886396).
The supplied proof credits [Ian Qvist's prior Lean proof, PR #3357](https://github.com/lefttosolve2/open-math-agents/pull/3357) (head cd327916891d07f63014969bb94386fb16dfb99b).
Both source and target repositories currently report Apache-2.0, but a full comparison of the exact historical revision and license remains pending. The supplied file describes its free-transversal proof as independently implemented; this has not been independently established. No priority claim is made. See NOTICE.

## Registry and upstream

Read [Palomar's instructions](https://palomar-registry.org/how-to-submit).
After verification and maintainer review, use the full immutable commit SHA in
https://submit.palomar-registry.org/. Retain the private status URL. Once registered, open a small Formal Conjectures PR adding the real Palomar link to the GCH variant only; leave the open main theorem unchanged. See [CONTRIBUTION-PIPELINE.md](CONTRIBUTION-PIPELINE.md).

## Directional thresholds, packing, factorization, localization

The comparator package also checks exact local ZFC directional thresholds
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
