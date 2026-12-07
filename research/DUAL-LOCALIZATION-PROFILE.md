# Dual localization: a finite-successor bounding criterion

Candidate Lean formalization of Section 1a of [FINITE-GAP-LOCALIZATION.md](FINITE-GAP-LOCALIZATION.md).
The covering-side theorem already in FiniteLocalization.lean passed
[three-kernel replay](https://github.com/Svyable/erdos-1168/actions/runs/47723317285).
This is a new Lean candidate for the dual written argument, not new evidence
that the original Erdős partition problem is solved.

Fix infinite cardinals μ_n, d a finite successor gap, and a cardinal κ.
SmallLoc means every indexed family of rows of size <κ is eventually
captured by a single width-μ slalom. SmallDom means every such family
has a single common eventual strict upper bound. In both definitions
the cutoff depends on the row. The theorem asserts

    SmallLoc(Alph μ d, μ, κ)
      iff for all j<d, SmallDom(Alph μ (j+1), κ).

For positive d this is the bounding-side identity described in the paper:
the least size of an unlocalizable family is the minimum of the intermediate
bounding numbers, when those least sizes are defined. Lean directly
expresses the universal family-size criterion instead of defining the minima.
Unlike the covering proof, the bound κ need not be infinite.

Proof: restrict a common slalom to a smaller alphabet by coordinate
injections. Successor regularity supplies a strict upper bound of every
width-small coordinate set, giving each intermediate domination condition.
Conversely take a common eventual bound in the highest successor product,
encode each row's tail into the preceding alphabet, and use induction
to capture all encoded rows with one slalom. Pull back along the common
coordinate injections; the finitely many failures per row are absorbed
by taking the maximum of its two cutoffs. At d=0 use the full alphabet.
No PCF theorem or GCH, no assumption that μ_n increases, and no proof
of the arbitrary-ideal generalization in this candidate.

Independent profile: LocalizationDualChallenge, comparator-localization-dual.json,
solution Erdos1218.FiniteLocalizationDual, one theorem and four definition
targets. Original comparator unchanged. Reuse original definitions up/Alph.
The exact-head Lean build, named axiom audit, Comparator and three kernels
must pass before any certification. The proof and priority review are
not complete at the time this PR is opened. Relevant prior art:
[Slalom numbers](https://arxiv.org/abs/2406.19901),
[Shelah Sh:620](https://arxiv.org/abs/math/9804156), and the cited
sources in FINITE-GAP-LOCALIZATION.md. No external submissions made.
