# From packing to exhaustive strong coloring

AI-assisted paper theorem, Lean candidates for the two upper statements;
no claim of priority or solution of Erdős 1168. The factorization problem
requires equal infinite block sizes κ (not merely lower bounds) and
disjointness; otherwise exhaustive factorization into κ transversals is
not the same problem.

For infinite θ,κ and positive μ,ν, the universal factorization threshold
is max(μ⁺,ν⁺,θ). A factorization is a κ-indexed family of positive
transversals whose selections give a bijection onto every block. With
disjoint blocks this partitions their union, but it need not make the
union independent. This is strictly stronger than full-cardinal packing.

## Extension lemma

For a well-ordered index I with each predecessor segment of size <κ,
suppose both backward and forward neighborhood bounds are <κ, each
block has size ≥κ, and S⊂I has size <κ. A positive partial transversal
on S can be extended to a full one. In each unused block remove all
forbidden neighbors of the preassigned vertices. Each removed set has
size at most |S|·max(μ,ν)<κ. The block keeps its original cardinality.
On the unassigned suborder, use the forward local greedy lemma: each
predecessor segment has size <κ, and |I_{<i}|·ν<κ. Combine with the
prescribed vertices. No regularity assumption is needed.

## Factorization

There are at most κ vertices in all blocks, since θ≤κ and each size
equals κ. Enumerate requests (i,x∈W_i) injectively into the initial
ordinal κ. At stage t<κ remove all previously selected vertices
from each block. Each block still has size κ, since at most |t|<κ
have been removed. If the request at t exists and is not covered,
extend that single prescribed vertex; otherwise extend the empty
partial transversal. This gives κ disjoint transversals. Every vertex
is covered by its request stage, so the selections are bijective
in each block. This is valid even at singular κ.

## Necessity (paper, not yet formalized here)

If θ>κ, use equal-label forbidden edges between blocks; both bounds
are at most one, and a transversal would inject θ into κ.

If μ≥κ, choose indices a<b, and a single distinguished vertex x∈W_b.
Forbid all edges from x to W_a and no other cross-block edges. The
backward degree bound is κ, forward degrees are at most one.
No positive transversal contains x, so a partition is impossible.
If ν≥κ, use the same construction with x∈W_a and target block W_b.
These independent binary obstructions show sharpness.

The Lean candidate formalizes the extension and factorization sufficiency,
not yet the converse obstructions. Both are independent Comparator targets.
The existing packing and asymmetric results are untouched. The common
zero-degree case is outside the positive-bound classification.

Context: the finite problem is usually called strong coloring or
factorization into independent transversals, e.g. [On the Strong Chromatic
Number of Graphs](https://doi.org/10.1137/050633056) and [Approximate
packing of independent transversals in locally sparse graphs](https://doi.org/10.1016/j.jctb.2025.07.005).
The recent [Ore-type degree condition](https://arxiv.org/abs/2612.00775)
also treats finite parts; none of these references establishes priority
for the precise infinite-cardinal classification. Targeted search only.
