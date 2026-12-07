# Direct cut-slalom sufficiency for Erdős 1168

This is a companion to PR #9 (FINITE-GAP-LOCALIZATION.md) and merged
PR #10 (COORDINATE-COLLISION.md). Mathematical proof candidate, Lean
candidate pending CI. No priority or unconditional solution claim.

Let μ_n≥aleph_n and X_n be ordered sets with |X_n|>2^μ_n. Suppose
a family of κ=aleph_(ω+1) slaloms of widths μ_n captures all sequences
of cuts D_n⊆X_n eventually. Index the slaloms by κ. At α<κ
enumerate earlier slaloms by a subset of aleph_ω. At n take the
union U of cuts listed by the first aleph_n of those slaloms.
|U|≤μ_n. Select a_{α,n}<b_{α,n} with identical membership
signatures on U, possible since |X_n|>2^μ_n.

Two vertices have a positive edge if at some n their ordered pairs
have a shift collision. Color by the least such n plus one.
Each positive color is triangle-free. If A has κ vertices without
collisions, the sequence D_n={a_{α,n}:α∈A} omits all b_{α,n}.
Pick a slalom capturing D_n eventually and an α∈A above its index.
At all sufficiently large n the slalom is active in α's local
enumeration, so the endpoints agree on membership in D_n:
contradiction.

No prefix counts, chromatic ideal cofinality, independent cut families
or row injectivity are needed for this sufficient direction.

Combining with the finite-gap localization theorem, a fixed finite d
suffices if |X_n|>2^μ_n and 2^|X_n|≤μ_n^{+d}, and all d intermediate
successor products have small eventual domination numbers. For d=3
take X_n of size μ_n^{++}, using GCH at μ_n and μ_n^{++} only
(not at μ_n^+). GHS Claim 2.7 plus direct σ-closure implies the needed
cover in their published SCH-failure model, as proved in PR #9's
paper ledger; their forcing result is an external mathematical input.

The general cut-localization hypothesis is implied by SCH when
aleph_ω is strong limit and also holds in the GHS model with failure
of SCH. The finite-three-product criterion itself includes local
power hypotheses not implied by SCH at aleph_ω alone; its disjunction
with SCH is strictly weaker in the relative consistency sense.
