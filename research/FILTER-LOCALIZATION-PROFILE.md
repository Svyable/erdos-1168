# Localization along arbitrary filters: covering and bounding criteria

Candidate Lean generalization of the two independently verified finite-successor
results. Fix an arbitrary index type I in the same universe as the coordinate
cardinals, a filter L on I, infinite cardinals μ_i, and fixed finite depth d.
All eventual assertions are relative to L. Width bounds hold at every coordinate.

For infinite κ, the covering-side equivalence says a width-μ slalom family
of size ≤κ captures every row eventually iff each intermediate successor
product has a strict eventual dominating family of size ≤κ. The bounding
equivalence says every family of size <κ has a common width-μ slalom iff
every intermediate product has the corresponding common strict eventual
bound property. The latter works for any κ.

The proof reuses the verified coordinatewise cardinal estimates; restriction
is pointwise, while composition intersects the two filter-large sets on
which encoding and capture succeed. Thus no countability, countable
completeness, ultrafilterhood, or index cofinality hypothesis is needed.
Arbitrary proper ideals are interpreted through their dual filters.
The formal statements even allow the bottom filter; the numerical invariant
interpretations require nondegenerate settings and existence of minima.

For positive finite d, the usual covering maximum and bounding minimum
identities are interpretations of the threshold theorems, not separately
formalized minima. No unbounded coordinatewise successor distances are
asserted.

Prior work: the arbitrary-ideal extension is already described in
FINITE-GAP-LOCALIZATION.md §1a. This is a new Lean candidate for that argument,
not a claim of priority. Compare [Slalom numbers](https://arxiv.org/abs/2406.19901)
and [Shelah Sh:620](https://arxiv.org/abs/math/9804156).
The original Erdős 1168 problem remains open in this work.

Independent profile: FilterLocalizationChallenge.lean, two theorem and
seven definition targets, comparator-filter-localization.json. Original
profiles unchanged. No new dependencies, no local tests run. Exact-head CI,
permitted-axiom audit, Comparator and all three kernels required before
certification. No external submission or registry acceptance.
