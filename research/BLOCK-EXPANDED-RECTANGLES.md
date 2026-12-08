# Remove the strong-limit restriction from the existential rectangle normal form

Status: mathematical proof argument and Lean candidates. No new negative
partition relation or priority claim. This complements the oriented
rectangle-core work in PR #58, without depending on or modifying it.

Let μ be infinite, κ=μ⁺. Assume a witness c on the initial ordinal κ.
The following transforms that witness into one made entirely from
ordinally separated μ-by-κ monochromatic rectangles, with at most κ
rectangles per color. It requires no strong-limit or power hypothesis.

1. In every A⊆κ of size κ the large-star-or-zero lemma supplies x∈A
   and positive color n with κ neighbors in A. At most μ of them are
   ≤x; hence κ are later. Let T(x,n) be all strictly later neighbors
   of x in that color. Keep only stars with |T(x,n)|=κ. Every large
   A still contains an edge of a retained star. No triangle is added.
2. Replace every vertex x by μ copies, ordered in a block B_x. Since
   μ·κ=κ in ordinal multiplication (every proper initial segment has
   cardinal ≤μ and the product is cofinal in κ), the lexicographic
   block order is again of type κ. Every κ-sized subset projects to
   κ distinct original vertices: ≤μ blocks would contain ≤μ²=μ points.
3. For each retained star, use L=B_x and R=union of B_y for y∈T(x,n).
   Then |L|=μ, |R|=κ, and every point of L is below every point of R.
   Every edge projects to an original n-edge. Thus the triangle rule
   holds, and by step 1 every κ-sized set hits a rectangle. Give each
   pair its least applicable positive color, or zero if none.
   This is a negative witness of the prescribed rectangle form.

Conversely, any such rectangle system whose layers are triangle-free and
which hits every κ-sized set gives the negative arrow by least adjacency.
Therefore the **existential** oriented μ-by-κ rectangle criterion holds
at every infinite successor cardinal, including ℵ_(ω+1) without SCH or
the strong-limit assumption. In particular it is valid in the residual
non-strong-limit regime. The right sides are unions of whole blocks, and
every left side is one block, so distinct left blocks are equal or disjoint.

Important distinction: PR #58 proves a stronger lossless pruning result
inside the original coloring under strong-limit assumptions. The present
construction changes the vertices and may enlarge individual left
rectangles; it does NOT strengthen that same-coloring pruning theorem.
It also does not construct a witness from ZFC alone; the converse remains
a construction target, now in one normal form across both residual regimes.

## Lean scope

StarBlowup.lean proves the general projection bound, cardinalities and
separation of the rectangle sides, projection of positive edges,
triangle-freeness, and hereditary hitting from the original large-star
lemma. The general V is linearly ordered with initial segments ≤μ; the
block B has cardinal ≤μ for hitting and exactly μ with a supplied point
for size. The paper specializes to V=κ, B=μ, and identifies the lexicographic
ordinal product with κ. That final ordinal identification and exact
equality of the right size with κ are not separate Lean targets.

Five theorem candidates, four definition targets, independent Mathlib-only
Challenge and exact-head three-kernel replay. No additional dependencies,
local Lean execution, external submission or priority assertion.

References: RainbowClique.lean (large_star_or_zero), PR #58
(ORIENTED-RECTANGLE-CORE.md), CoordinateCollision.lean (least adjacency),
[Garti–Hayut–Shelah](https://arxiv.org/abs/2502.16625).
