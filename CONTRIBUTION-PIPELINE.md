# Research and upstream contribution protocol

## Branch roles

Svyable/formal-conjectures/main is an upstream mirror, not a research integration branch. At the start of each contribution:

```bash
git fetch upstream
git fetch origin
git switch main
git merge --ff-only upstream/main
git push origin main
git switch -c erdos-N-short-scope upstream/main
```

Configure upstream once: git remote add upstream https://github.com/google-deepmind/formal-conjectures.git. If the mirror has diverged, stop, inspect and preserve any unique commits on a named branch; never blindly force-update main. Rebase only the topic branch onto upstream/main, verify git range-diff, run the relevant checks, then use --force-with-lease only on a contributor-owned topic branch. Never rewrite someone else's branch. Keep existing open PR branches separate; do not rebase for its own sake.

## Evidence gates

1. Search prior work, issue assignments, open PRs, and Palomar for the exact claim. Cite primary mathematics and earlier formalizations. Sign Google's CLA if required.
2. Record upstream SHA and exact theorem type. Check quantifiers, universes, color conventions, cardinal vs ordinal targets, and assumptions. Prefer shared definitions.
3. Put long proofs in a dedicated repository. Pin Lean/Mathlib and retain immutable proof revisions. Maintain one independent Challenge, no hidden assumptions, matched Solution, and Comparator definition_names for mathematical predicates.
4. Run clean CI and Comparator. Check #print axioms. Do not interpret a successful build containing sorry as a proof.
5. Audit provenance and human-readable statement fidelity. Document AI involvement and review honestly. Do not claim novelty from a new formalization of a classical theorem.
6. Register the exact validated SHA with Palomar. Keep the review/status URL. After reading the review and approving publication, use its actual ID, not a guessed URL.
7. Open one focused upstream issue/PR per logically independent claim (one problem per PR is the default). Add formal_proof using lean4 at the actual Palomar entry; retain category research solved for an existing solved variant; do not mark the open main statement solved. Run lake --wfail build 'FormalConjectures.ErdosProblems.«1168»' for the affected module, check diff, link issue and disclose AI assistance. Respect upstream review; do not bypass the Palomar linter.

## Research queue

- 1168: isolate the local cardinal arithmetic used in mk_Req_le. The proof only visibly invokes GCH at omega in that lemma; prove a standalone variant from 2^(aleph_omega) = aleph_(omega+1), then see if the enumeration hypothesis #Req <= #Vtx can be weakened. Establish these with Lean and literature review before claiming new mathematics.
- 1218: retain the existing ZFC same-first-target result separately. Verify registry status before attaching its proof tag. Audit the uploaded bundle's GCH pair theorem and small-cofinality triple results independently; only submit exact established claims. The restricted 1167 step is reported equivalent to corrected 1218 under GCH, not a solved intermediate problem.
- 1218 frontier: formalize the paper-only bounded-common-neighborhood sufficient condition (Theorem A-prime) and its obstruction for usual cofinality lifts; investigate whether a suitable coloring exists at the target cardinal. Any use of square or tree principles must be stated as a hypothesis, not smuggled into GCH. Do not claim independence without appropriate models and consistency-strength analysis.

Keep research, verification and upstream indexing as separate milestones. Pin successful proof revisions; run compatibility checks against latest upstream on a separate branch rather than updating proof dependencies blindly.

## Local threshold registration gate

The exact countable transversal theorem is not an upstream solved Erdős
variant. Do not attach a Palomar proof link for it to the open 1168 or 1218
statement. Before submitting the expanded result, verify the exact candidate
SHA with the default comparator configuration (all four theorems and four
definitions); inspect the nine named sharpness axiom reports; validate the
v0.4 metadata and obtain the provenance and responsible-maintainer approval
required by the registry. The manually dispatched full preflight workflow
accepts an explicit immutable commit: supply the actual verified SHA rather
than relying on a stale default. Pushes to `ci/palomar-preflight` test the exact
pushed commit; manual dispatch requires a full source SHA. The fixed local
request ID `erdos1168new` is twelve lowercase alphanumeric characters, as
required by the pinned pipeline; it is not a registry entry ID. A successful
preflight is not registration.

The [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and [submission instructions](https://palomar-registry.org/how-to-submit)
apply at the time of submission. Check prior work on free-set and transversal
thresholds; avoid priority claims and determine whether the local result
belongs in the expanded entry or a separate one before submitting.
